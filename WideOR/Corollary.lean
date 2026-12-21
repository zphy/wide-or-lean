import WideOR.Bounds
open Finset
noncomputable section
namespace WideOR

/-- An accuracy goal can use either error convention. -/
def Accurate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Net V} {I : Wires} (b : Data L I) (o : Readout L) (M : Op V) (tol : ℝ) :=
  booleanError b o M ≤ tol ∨
  ∃ (U : Type) (_inst : NormedAddCommGroup U) (_scal : NormedSpace ℝ U)
    (u : Oracle U b o) (A : V →L[ℝ] V), A.toLinearMap = M ∧ coherentError u A ≤ tol

/-- Per-instance quantifiers express eventual superlinearity for any family.
w counts the wires beyond the inputs and one answer wire. -/
theorem obstruction (d : ℕ) (C c : ℝ) (hc : 0 < C) (hr : 0 < c) :
    ∃ n₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {L : Net V} {I Ω : Wires} {s w : ℕ} {M : Op V} (b : Data L I) (o : Readout L),
      n₀ ≤ I.card → Ω.card ≤ I.card + 1 + w → Circuit L Ω d s M →
      (Accurate b o M 0 ∨ Accurate b o M ((2 : ℝ) ^ (-(c * I.card)))) →
      C * I.card < s ∧ C * I.card < w := by
  let B := C + d * (C + 2)
  have hb : 0 < B := by unfold B; positivity
  let α := min 1 (c / 4)
  have ha : 0 < α := lt_min (by norm_num) (by positivity)
  have hu : α ≤ 1 := min_le_left _ _
  have lt : 2 * α < c := by linarith [show α ≤ c / 4 from min_le_right _ _]
  obtain ⟨n,h⟩ := coherent d B α hb ha hu
  obtain ⟨m,g⟩ := boolean d B α hb ha hu
  refine ⟨n+m+1, ?_⟩
  intro V _ _ L I Ω s w M b o big width circ good
  have pos : (1 : ℝ) ≤ I.card := by exact_mod_cast (show 1 ≤ I.card by omega)
  have np : (0 : ℝ) < I.card := by linarith
  have high : B * I.card < (s : ℝ) := by
    by_contra! low
    have gap (x : ℝ) (hx : x < c) :
        (2 : ℝ) ^ (-(c * I.card)) < 2 ^ (-(x * I.card)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg (mul_lt_mul_of_pos_right hx np))
    have fail (t : ℝ) (le : t ≤ (2 : ℝ) ^ (-(c * I.card))) : ¬Accurate b o M t := by
      rintro (p | ⟨U, inst, scal, u, A, rfl, e⟩)
      · exact (not_lt_of_ge ((g b o (by omega) low circ).trans (p.trans le))) (gap _ lt)
      · exact (not_lt_of_ge ((h b o u A (by omega) low circ).trans (e.trans le)))
          (gap _ (by linarith))
    exact good.elim (fail _ (by positivity)) (fail _ le_rfl)
  constructor
  · have bc : C ≤ B := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_right bc np.le).trans_lt high
  · by_contra! small
    have total : (Ω.card : ℝ) ≤ (I.card : ℝ) + 1 + w := by exact_mod_cast width
    have vol : (s : ℝ) ≤ d * (Ω.card : ℝ) := by exact_mod_cast circ.volume
    have ww : (Ω.card : ℝ) ≤ (C+2) * I.card := by linarith
    have v := vol.trans (mul_le_mul_of_nonneg_left ww (Nat.cast_nonneg d))
    unfold B at high
    linarith [mul_pos hc np]

/-- The Boolean bound with an extra factor of one half. -/
theorem paperBoolean (d : ℕ) (C α : ℝ) (hc : 0 < C) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {L : Net V} {Ω I : Wires} {s : ℕ} {M : Op V} (b : Data L I) (o : Readout L),
      n₀ ≤ I.card → (s : ℝ) ≤ C * I.card → Circuit L Ω d s M →
      (2 : ℝ) ^ (-(2 * α * I.card) - 1) ≤ booleanError b o M := by
  obtain ⟨n,h⟩ := boolean d C α hc ha hu
  refine ⟨n, ?_⟩
  intro V _ _ L Ω I s M b o big cost circ
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (h b o big cost circ)
end WideOR
