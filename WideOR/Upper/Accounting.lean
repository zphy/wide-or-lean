import WideOR.Upper.Shorter

noncomputable section
open Filter Real
namespace WideOR.Upper

def overhead (s n : ℕ) (seed : ℝ) := 30 * (blocks s n : ℝ) + seed
def budget (s n : ℕ) (A : ℝ) := A * blocks s n * iterLog (s+1) n

theorem bell_budget (h : ℕ) {A ε : ℝ} (pa : 0 ≤ A) (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let k := remainder h n
      ∀ c d : ℝ, c ≤ budget 1 k A → d ≤ budget 1 (k+1) A →
        bellArity h n (2*overhead 1 k c + overhead 1 (k+1) d) ≤ (coefficient h+ε)*n ∧
        1 + 2*overhead 1 k c + overhead 1 (k+1) d ≤ ε*n := by
  have grow := grows_remainder h
  have grow' : Tendsto (fun n => remainder h n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) grow
  have bound := block_budget 0 pa (by positivity : 0 < ε/10)
  filter_upwards [grow.eventually bound,grow'.eventually bound,eventually_ge_atTop 1,
    (iter_grows 0).eventually (eventually_ge_atTop ((42*(stride h:ℝ)+15)/(ε/2)))]
    with n left right hn cap
  intro k c d sc sd
  have l := (left c sc).1
  have r := (right d sd).1
  rw [block_count] at l r
  have small : 42*(stride h:ℝ)+15 ≤ n*(ε/2) := (div_le_iff₀ (by positivity)).mp cap
  have u : k ≤ n := Nat.sub_le _ _
  have l' : overhead 1 k c ≤ (ε/10)*n := by
    unfold overhead
    change 14*(k:ℝ) + 30*blocks 1 k + c ≤ _ at l
    linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast u) pe.le]
  have r' : overhead 1 (k+1) d ≤ (ε/10)*(2*n) := by
    unfold overhead
    change 14*(↑(k+1 : ℕ):ℝ) + 30*blocks 1 (k+1) + d ≤ _ at r
    have a : (↑(k+1 : ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show k+1 ≤ 2*n by omega)
    linarith [mul_le_mul_of_nonneg_left a pe.le]
  have pos : 0 ≤ ε*n := by positivity
  constructor
  · apply le_trans (bell_count h n _)
    linarith
  · linarith [Nat.cast_nonneg (α := ℝ) (stride h)]

end WideOR.Upper
