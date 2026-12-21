import WideOR.Upper.Composed
import WideOR.Upper.Scale

noncomputable section
open Filter Real
namespace WideOR.Upper

def spent (B s n : ℕ) : ℝ := charges B s (countBits s n)

/-- B is a proposed constant for the leaf gate charge. The scratch
dimension and error hold without a gate-count assumption. -/
theorem block_family {s B : ℕ} (hs : 1 ≤ s) (pb : 1 ≤ B) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Meets s n (blockError s n) ∧
      Fintype.card (Scratch s n) = 2^workBits s n ∧
      (workBits s n : ℝ) ≤ ε*n ∧ blockArity n (blocks s n) (spent B s n) ≤ (14+ε)*n := by
  have factor : 0 ≤ scaleFactor B s := by unfold scaleFactor; positivity
  filter_upwards [explicit_block hs,block_upper hs factor pe,
    charge_budget B hs,work_le hs B pb] with n actual bound budget size
  obtain ⟨cost,space⟩ := bound.2 _ budget
  exact ⟨actual,scratch_card _ _,size.trans space,cost⟩

def bellWork (k : ℕ) := 1 + workBits 1 k + workBits 1 (k+1)
abbrev BellScratch (k : ℕ) := Bool × Scratch 1 k × Scratch 1 (k+1)

theorem bell_card (k : ℕ) : Fintype.card (BellScratch k) = 2^bellWork k := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,scratch_card,scratch_card,
    bellWork,pow_add,pow_add,pow_one,mul_assoc]

theorem space_overhead {B : ℕ} (pb : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (workBits 1 n : ℝ) ≤ overhead 1 n (spent B 1 n) := by
  filter_upwards [work_le le_rfl B pb] with n h
  apply h.trans
  unfold overhead spent
  linarith [Nat.cast_nonneg (α := ℝ) (blocks 1 n)]

/-- The scratch consists of a flag and the disjoint workspaces of the
two shorter oracles. The borrowed qubits are part of the input. -/
theorem bell_family {h B : ℕ} (hh : 2 ≤ h) (pb : 1 ≤ B) {ε : ℝ} (pe : 0 < ε) :
    0 < rate h / 2 ∧ coefficient h ≤ 19/2 + 44/(h:ℝ) ∧
    ∀ᶠ n : ℕ in atTop, let k := remainder h n
      BuiltBell h n (exp (-(rate h / 2 * (log n)^2))) ∧
      Fintype.card (BellScratch k) = 2^bellWork k ∧ (bellWork k : ℝ) ≤ ε*n ∧
      bellArity h n (2*overhead 1 k (spent B 1 k) + overhead 1 (k+1) (spent B 1 (k+1))) ≤
        (coefficient h+ε)*n := by
  have factor : 0 ≤ scaleFactor B 1 := by unfold scaleFactor; positivity
  have bound := (charge_budget B (le_refl 1)).and (space_overhead pb)
  have grow := grows_remainder h
  have grow' : Tendsto (fun n => remainder h n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) grow
  refine ⟨(bell_composed h).1,small_coefficient hh,?_⟩
  filter_upwards [(bell_composed h).2,grow.eventually bound,grow'.eventually bound,
    bell_budget h factor pe] with n actual a b total
  obtain ⟨cost,space⟩ := total _ _ a.1 b.1
  refine ⟨actual,bell_card _,?_,cost⟩
  unfold bellWork
  push_cast
  unfold spent at a b
  linarith [a.2,b.2,Nat.cast_nonneg (α := ℝ) (workBits 1 (remainder h n))]

theorem depth_budgets (h : ℕ) :
    2*9 + layers 1 = 102 ∧
    2*(10*h^2+2*h+8) + 3*(2*9 + layers 1) = 20*h^2+4*h+322 := by
  rw [show 2*9 + layers 1 = 102 by decide]
  exact ⟨rfl,(depth_count h).2⟩

end WideOR.Upper
