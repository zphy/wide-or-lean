import WideOR.Upper.Families
import WideOR.Upper.BlockPass
import WideOR.Upper.Leaf
import WideOR.Upper.Dyadic

open Finset Filter Real
open scoped Classical
noncomputable section
namespace WideOR.Upper.Layers

/-- Charge both the forward and inverse subcalls. At each leaf include
the larger of the layer arity sum and the copy-space allocation. This
is a numerical schedule, independent of any circuit serialization. -/
def cost : ℕ → ℕ → ℕ
  | 0,n => max (leafLayers n).sum (copySpace n)
  | s+1,n => 2 * groups n * cost s (bitsNeeded n) + cost s (groups n)

theorem cost_bound (s n : ℕ) (hn : 2 ≤ n) :
    cost s n ≤ charges 100 s n := by
  induction s generalizing n with
  | zero =>
    have h := leaf_budget (show 1 ≤ n by omega)
    exact max_le h.2.1 h.2.2
  | succ s ih =>
    obtain ⟨a,b,_⟩ := group_bounds hn
    rw [cost,charges]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ a)) (ih _ b)

def seedBudget (s n : ℕ) : ℝ := cost s (countBits s n) + (dyadicExtra s n : ℝ)
def factor (s : ℕ) : ℝ := scaleFactor 100 s + 2*(3*4^(s+1)+5)

theorem seed_estimate {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, seedBudget s n ≤ budget s n (factor s) := by
  filter_upwards [count_range hs,charge_budget 100 hs,dyadic_cost s] with n p u v
  have h : (cost s (countBits s n) : ℝ) ≤ charges 100 s (countBits s n) := by
    exact_mod_cast cost_bound s _ p.1
  unfold seedBudget factor budget
  unfold budget at u v
  linarith

/-- All seed controls, including those of incomplete blocks, admit
the same two extra fanout layers on each pass. The arity and space
conclusions refer to the schedule budgets, not a gate-list compiler. -/
theorem block_result {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ (hb : 0 < width s n) (fit : n ≤ blocks s n * width s n)
         (f : Slots n → Fin (2*blocks s n)),
        Function.Injective (fun i => (i.1,f i)) ∧
          Accurate (sandwich (nine hb fit f) (wire seedWires (seedCall s n)))
            ∅ (zeros s n) (blockError s n)) ∧
      blockArity n (blocks s n) (seedBudget s n) ≤ (14+ε)*n ∧
      3*(blocks s n : ℝ) + seedBudget s n ≤ ε*n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have pos : 0 ≤ factor (j+1) := by unfold factor scaleFactor; positivity
  filter_upwards [explicit_block hs,seed_estimate hs,block_budget j pos pe] with n g a b
  obtain ⟨W,⟨hb,fit,f,inj,rfl⟩,h⟩ := g
  refine ⟨⟨hb,fit,f,inj,?_⟩,b _ a⟩
  rw [block_schedule _ _ _ inj]
  exact h

def extra (k : ℕ) := 2*overhead 1 k (seedBudget 1 k) + overhead 1 (k+1) (seedBudget 1 (k+1))

theorem bell_result {h : ℕ} (hh : 2 ≤ h) {ε : ℝ} (pe : 0 < ε) :
    0 < rate h / 2 ∧ coefficient h ≤ 19/2 + 44/(h:ℝ) ∧
    ∀ᶠ n : ℕ in atTop,
      BuiltBell h n (exp (-(rate h / 2 * (log n)^2))) ∧
      bellArity h n (extra (remainder h n)) ≤ (coefficient h+ε)*n ∧
      1 + extra (remainder h n) ≤ ε*n := by
  have pos : 0 ≤ factor 1 := by unfold factor scaleFactor; positivity
  have grow := grows_remainder h
  have grow' : Tendsto (fun n => remainder h n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) grow
  refine ⟨(bell_composed h).1,small_coefficient hh,?_⟩
  filter_upwards [(bell_composed h).2,grow.eventually (seed_estimate le_rfl),
    grow'.eventually (seed_estimate le_rfl),bell_budget h pos pe] with n t u v w
  obtain ⟨size,space⟩ := w _ _ u v
  refine ⟨t,size,?_⟩
  unfold extra
  linarith

end WideOR.Upper.Layers
