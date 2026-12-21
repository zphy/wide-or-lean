import WideOR.Upper.Tests
import WideOR.Upper.Clean
import WideOR.Upper.Accounting

/-! Coherent tests in the ideal-OR model, with separate schedule arithmetic.
The resource expressions below are budgets, not the cost of an extracted circuit. -/

noncomputable section
open Filter Real
namespace WideOR.Upper

/-- A dyadic block test using 2m parity bits and m weight bits.
The clean conclusion has no flag and includes the inverse test. -/
def BlockAt (s n : ℕ) : Prop :=
  ∃ hb : 0 < width s n, ∃ fit : n ≤ blocks s n * width s n,
    ∃ f : Slots n → Fin (2*blocks s n), Function.Injective (fun j => (j.1,f j)) ∧
    ∃ W : Finset (Fin n) → Test (PhaseSeed (Fin (2*blocks s n)) (Fin (blocks s n))),
      W ∅ = LinearIsometryEquiv.refl ℂ _ ∧
      (∀ D, D.Nonempty → ret (W D) (pzero _ _) =
        phaseReturn (width s n) (checks f D) (weight hb fit D)) ∧
      Clean W ∅ (pzero _ _) (blockError s n)

theorem blocks_eventually (s : ℕ) : ∀ᶠ n : ℕ in atTop, BlockAt (s+1) n := by
  filter_upwards [block_parameters s] with n h
  obtain ⟨_,_,_,rfl,rfl,hb,fit,room,err⟩ := h
  have t := blockTest hb fit room err
  obtain ⟨f,inj,W,id0,r,good⟩ := t
  exact ⟨hb,fit,f,inj,W,id0,r,clean_of_coherent _ _ _ good⟩

/-- First upper bound. The coherent test uses an exact middle seed OR.
The arity and workspace estimates assume the displayed seed budget. -/
theorem block_upper {s : ℕ} (hs : 1 ≤ s) {A ε : ℝ} (pa : 0 ≤ A) (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, BlockAt s n ∧
      ∀ seed : ℝ, seed ≤ budget s n A →
        blockArity n (blocks s n) seed ≤ (14+ε)*n ∧
        3*(blocks s n : ℝ) + seed ≤ ε*n := by
  cases s with
  | zero => omega
  | succ s => exact (blocks_eventually s).and (block_budget s pa pe)

/-- The ideal Bell test uses the entire remainder as arbitrary borrowed
input, including the bits beyond the final complete group. -/
def BellAt (h n : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ BellTest (n / stride h) h (n % stride h) t (bellError h n)

/-- Second upper bound. The Bell test has ideal flag and middle ORs.
Both shorter clean tests exist. Their errors and their schedule budgets
are combined here numerically. See bell_hybrid for the substitution rule. -/
theorem bell_upper {h : ℕ} (hh : 2 ≤ h) {A ε : ℝ} (pa : 0 ≤ A) (pe : 0 < ε) :
    0 < rate h ∧ coefficient h ≤ 19/2 + 44/(h:ℝ) ∧
    ∀ᶠ n : ℕ in atTop, let k := remainder h n
      BellAt h n ∧ BlockAt 1 k ∧ BlockAt 1 (k+1) ∧
      2*blockError 1 k + blockError 1 (k+1) + bellError h n ≤
        exp (-(rate h / 2 * (log n)^2)) ∧
      ∀ c d : ℝ, c ≤ budget 1 k A → d ≤ budget 1 (k+1) A →
        bellArity h n (2*overhead 1 k c + overhead 1 (k+1) d) ≤ (coefficient h+ε)*n ∧
        1 + 2*overhead 1 k c + overhead 1 (k+1) d ≤ ε*n := by
  have grow := grows_remainder h
  have grow' : Tendsto (fun n => remainder h n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) grow
  refine ⟨rate_pos h,small_coefficient hh,?_⟩
  filter_upwards [bell_parameters h,grow.eventually (blocks_eventually 0),
    grow'.eventually (blocks_eventually 0),total_error h,bell_budget h pa pe]
    with n param a b err cost
  obtain ⟨k,t,room,pos,small,loss⟩ := param
  exact ⟨⟨t,pos,bellTest _ room pos small loss⟩,a,b,err,cost⟩

/-- Conditional on the three clean-prefix error estimates in a common
state space, including the inverse estimate for the last call. -/
theorem bell_hybrid {V : Type} [NormedAddCommGroup V] (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v target : V) (A B C a b c : V → V),
      Isometry B → Isometry C →
      dist (A v) (a v) ≤ blockError 1 (remainder h n) →
      dist (B (a v)) (b (a v)) ≤ blockError 1 (remainder h n+1) →
      dist (C (b (a v))) (c (b (a v))) ≤ blockError 1 (remainder h n) →
      dist (c (b (a v))) target ≤ bellError h n →
      dist (C (B (A v))) target ≤ exp (-(rate h / 2 * (log n)^2)) := by
  filter_upwards [total_error h] with n err
  intro v t A B C a b c iB iC ha hb hc hi
  exact (hybrid v t A B C a b c iB iC ha hb hc hi).trans err

end WideOR.Upper
