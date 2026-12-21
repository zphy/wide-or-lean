import WideOR.Qubits
import WideOR.Corollary
open Finset
noncomputable section
open scoped Classical
namespace WideOR.Qubits

variable {Ω I : Wires} {a : ℕ}

/-- All amplitudes with any nonzero workspace bit vanish. -/
def initialized (Ω D : Wires) : Submodule ℝ (State Ω) where
  carrier := {v | ∀ x : Bits Ω, ∀ j : ↥Ω, j.val ∉ D → x j = true → v x = 0}
  zero_mem' := by intro x j _ _; rfl
  add_mem' := by
    intro v w hv hw x j hj h
    rw [PiLp.add_apply, hv x j hj h, hw x j hj h, add_zero]
  smul_mem' := by
    intro c v hv x j hj h
    rw [PiLp.smul_apply, hv x j hj h, smul_zero]

def orBits (I : Wires) (a : ℕ) (x : Bits Ω) : Bits Ω :=
  if ∃ i ∈ I, bit i x = true then toggle {a} x else x

def ideal (Ω I : Wires) (a : ℕ) :
    initialized Ω (insert a I) →L[ℝ] initialized Ω (insert a I) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.codRestrict _ ((pull (orBits I a)).comp (initialized Ω (insert a I)).subtype)
      (by
        intro v x j hj hx
        apply v.property (orBits I a x) j hj
        have ne : j.val ≠ a := fun e => hj (mem_insert.mpr (.inl e))
        unfold orBits
        split <;> simp [toggle, ne, hx]))

def word (a : ℕ) (S : Wires) (z : Bool) := if z then insert a S else S

def logicalKet (Ω I : Wires) (a : ℕ) (S : Wires) (z : Bool) :
    initialized Ω (insert a I) :=
  if sub : S ⊆ I then
    ⟨basis Ω (word a S z), by
      intro x j hj hx
      have inc : word a S z ⊆ insert a I := by
        unfold word
        split
        · exact insert_subset (mem_insert_self _ _) (sub.trans (subset_insert _ _))
        · exact sub.trans (subset_insert _ _)
      have ne : x ≠ bits Ω (word a S z) := by
        intro e
        rw [e] at hx
        exact hj (inc (of_decide_eq_true hx))
      simp [basis, ne]⟩
  else 0

theorem lk {S : Wires} (h : S ⊆ I) (z : Bool) :
    (logicalKet Ω I a S z).val = basis Ω (word a S z) := by simp [logicalKet,h]

theorem or_action (hi : I ⊆ Ω) (ha : a ∉ I) {S : Wires} (hs : S ⊆ I) (z : Bool) :
    ideal Ω I a (logicalKet Ω I a S z) =
    logicalKet Ω I a S (if S = ∅ then z else !z) := by
  apply Subtype.ext
  change pull (orBits I a) (logicalKet Ω I a S z).val = _
  rw [lk hs, lk hs]
  have pred (x : Bits Ω) :
      (∃ i ∈ I, bit i (toggle {a} x) = true) ↔ ∃ i ∈ I, bit i x = true := by
    have eq (i : ℕ) (h : i ∈ I) : bit i (toggle {a} x) = bit i x :=
      outside (by simp [show i ≠ a from fun e => ha (e ▸ h)]) x
    exact ⟨fun ⟨i,h,e⟩ => ⟨i,h,(eq i h).symm.trans e⟩,
      fun ⟨i,h,e⟩ => ⟨i,h,(eq i h).trans e⟩⟩
  have inv : Function.Involutive (orBits (Ω := Ω) I a) := by
    intro x
    by_cases e : ∃ i ∈ I, bit i x = true
    · simp only [orBits, if_pos e, if_pos ((pred x).mpr e), twice {a} x]
    · simp [orBits,e]
  apply onBasis inv
  have p : (∃ i ∈ I, bit i (bits Ω (word a S z)) = true) ↔ S ≠ ∅ := by
    have e (i : ℕ) (h : i ∈ I) : bit i (bits Ω (word a S z)) = true ↔ i ∈ S := by
      have ne : i ≠ a := fun e => ha (e ▸ h)
      cases z <;> simp [bit,bits,word,hi h,ne]
    constructor
    · rintro ⟨i,h,one⟩
      exact nonempty_iff_ne_empty.mp ⟨i,(e i h).mp one⟩
    · intro ne
      obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr ne
      exact ⟨i,hs h,(e i (hs h)).mpr h⟩
  rw [orBits, if_congr p rfl rfl]
  by_cases h : S = ∅
  · simp [h]
  have no : a ∉ S := fun m => ha (hs m)
  rw [if_pos h, if_neg h]
  funext j
  cases z <;> by_cases e : j.val = a <;> simp [word,toggle,bits,e,no]

theorem proj_basis (hw : a ∈ Ω) (S : Wires) :
    proj Ω a false (basis Ω S) = if a ∈ S then 0 else basis Ω S := by
  apply PiLp.ext
  intro x
  rw [proj_apply]
  by_cases e : x = bits Ω S
  · subst x
    by_cases h : a ∈ S <;> simp [bit,bits,hw,h]
  · by_cases h : a ∈ S <;> simp [h,basis,e]

def oracle (hi : I ⊆ Ω) (hw : a ∈ Ω) (ha : a ∉ I) :
    Oracle (initialized Ω (insert a I)) (data Ω I) (readout Ω a) where
  ket := logicalKet Ω I a
  unit := by
    intro x hx z
    change ‖(logicalKet Ω I a x z).val‖ = 1
    rw [lk hx]; simp [basis]
  J := (initialized Ω (insert a I)).subtypeL
  ideal := ideal Ω I a
  init := fun _ h => lk h false
  action := fun _ h => or_action hi ha h
  zero := by
    intro x hx
    change proj Ω a false (logicalKet Ω I a x false).val = basis Ω x
    rw [lk hx, proj_basis hw]
    exact if_neg (show a ∉ x from fun h => ha (hx h))
  one := by
    intro x hx
    change proj Ω a false (logicalKet Ω I a x true).val = 0
    rw [lk hx, proj_basis hw]
    exact if_pos (mem_insert_self _ _)

end WideOR.Qubits
