import WideOR.Restriction
import WideOR.Circuit
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
open Finset
noncomputable section
namespace WideOR

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {L : Net V} {I Ω : Wires} {d s : ℕ}
  {M : Op V}

/-- Use the zero-outcome projection. Only locality and contractivity are used. -/
structure Readout (L : Net V) where
  wire : ℕ
  P : Op V
  loc : L.onW {wire} P
  contract : ∀ v, ‖P v‖ ≤ ‖v‖

/-- The uninitialized logical register includes the answer. J appends the workspace.
The oracle toggles the answer exactly when the input subset is nonempty. -/
structure Oracle (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : Data L I) (o : Readout L) where
  ket : Wires → Bool → U
  unit : ∀ x ⊆ I, ∀ a, ‖ket x a‖ = 1
  J : U →L[ℝ] V
  ideal : U →L[ℝ] U
  init : ∀ x ⊆ I, J (ket x false) = b.ket x
  action : ∀ x ⊆ I, ∀ a, ideal (ket x a) = ket x (if x = ∅ then a else !a)
  zero : ∀ x ⊆ I, o.P (J (ket x false)) = b.ket x
  one : ∀ x ⊆ I, o.P (J (ket x true)) = 0

def coherentError {b : Data L I} {o : Readout L} (u : Oracle U b o) (A : V →L[ℝ] V) :=
  ‖A.comp u.J - u.J.comp u.ideal‖

/-- The bad amplitude is (1-P) on zero and P on every nonzero input. -/
def wrong (b : Data L I) (o : Readout L) (A : Op V) (x : Wires) : V :=
  let y := A (b.ket x)
  if x = ∅ then y - o.P y else o.P y

def booleanError (b : Data L I) (o : Readout L) (A : Op V) : ℝ :=
  I.powerset.sup' ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (fun x => ‖wrong b o A x‖ ^ 2)

theorem Readout.run (o : Readout L) : Run L 1 1 o.P := by
  have h : Run L 1 (mass {o.wire} 0 + 0) (1 * o.P) :=
    .step (.post o.wire o.P o.loc) .nil
  simpa [mass] using h

theorem coherentColumn (b : Data L I) (o : Readout L) (u : Oracle U b o) (A : V →L[ℝ] V) :
    Approx b I (o.P * A.toLinearMap) (b.ket ∅) (coherentError u A) := by
  intro x hx
  have eq : o.P (u.J (u.ideal (u.ket x false))) = if x = ∅ then b.ket ∅ else 0 := by
    rw [u.action x hx]
    split
    next e => subst x; exact u.zero _ hx
    next => exact u.one _ hx
  rw [← eq, Module.End.mul_apply, ← map_sub, ← u.init x hx]
  refine (o.contract _).trans ?_
  have h := (A.comp u.J - u.J.comp u.ideal).le_opNorm (u.ket x false)
  rw [u.unit x hx, mul_one] at h
  exact h

/-- Project after evaluation, then uncompute. The correct column on zero is
the original ket. On other inputs the correct projected column is zero. -/
theorem booleanColumn (b : Data L I) (o : Readout L) {R : Op V}
    (inv : R * M = 1) (iso : ∀ v, ‖R v‖ = ‖v‖) :
    Approx b I (R * (o.P * M)) (b.ket ∅) (Real.sqrt (booleanError b o M)) := by
  intro x hx
  apply Real.le_sqrt_of_sq_le
  have h : ‖wrong b o M x‖ ^ 2 ≤ booleanError b o M :=
    le_sup' (fun x => ‖wrong b o M x‖ ^ 2) (mem_powerset.mpr hx)
  apply le_trans _ h
  simp only [wrong, Module.End.mul_apply]
  split
  next e =>
    subst x
    have h0 : R (M (b.ket ∅)) = b.ket ∅ := by rw [← Module.End.mul_apply, inv]; rfl
    have eq : R (o.P (M (b.ket ∅))) - b.ket ∅ =
        R (o.P (M (b.ket ∅)) - M (b.ket ∅)) := by rw [map_sub, h0]
    rw [eq, iso, norm_sub_rev]
  next => rw [sub_zero, iso]

theorem coherent (d : ℕ) (C α : ℝ) (hc : 0 < C) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup U] [NormedSpace ℝ U] {L : Net V} {Ω I : Wires} {s : ℕ}
      (b : Data L I) (o : Readout L) (u : Oracle U b o) (A : V →L[ℝ] V),
      n₀ ≤ I.card → (s : ℝ) ≤ C * I.card → Circuit L Ω d s A.toLinearMap →
      (2 : ℝ) ^ (-(α * I.card)) ≤ coherentError u A := by
  obtain ⟨n, h⟩ := restricted (d+1) (C+1) α (by positivity) ha hu
  refine ⟨n+1, ?_⟩
  intro V U _ _ _ _ L Ω I s b o u A big cost circ
  have r := circ.both.1.seq o.run
  have pos : (1 : ℝ) ≤ I.card := by exact_mod_cast (show 1 ≤ I.card by omega)
  exact h (by omega) (by push_cast; linarith) r b (b.norm _ (empty_subset _))
    (coherentColumn b o u A)

theorem boolean (d : ℕ) (C α : ℝ) (hc : 0 < C) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {L : Net V} {Ω I : Wires} {s : ℕ} {M : Op V} (b : Data L I) (o : Readout L),
      n₀ ≤ I.card → (s : ℝ) ≤ C * I.card → Circuit L Ω d s M →
      (2 : ℝ) ^ (-(2 * α * I.card)) ≤ booleanError b o M := by
  obtain ⟨n, h⟩ := restricted (d+1+d) (2*C+1) α (by positivity) ha hu
  refine ⟨n+1, ?_⟩
  intro V _ _ L Ω I s M b o big cost circ
  obtain ⟨f, R, rev, inv, iso⟩ := circ.both
  have r := (f.seq o.run).seq rev
  have pos : (1 : ℝ) ≤ I.card := by exact_mod_cast (show 1 ≤ I.card by omega)
  have e := h (by omega) (by push_cast; linarith) r b (b.norm _ (empty_subset _))
    (booleanColumn b o inv iso)
  have nonneg : 0 ≤ booleanError b o M := by
    exact le_sup'_of_le (fun x => ‖wrong b o M x‖ ^ 2)
      (mem_powerset.mpr (empty_subset I)) (sq_nonneg _)
  rw [show -(2 * α * (I.card : ℝ)) = -(α * I.card) + -(α * I.card) by ring,
    Real.rpow_add (by norm_num)]
  exact (mul_self_le_mul_self (by positivity) e).trans_eq (Real.mul_self_sqrt nonneg)

end WideOR
