import WideOR.Upper.Resources

open Real Filter
noncomputable section
namespace WideOR.Upper

def blockError (s n : ℕ) := exp (-exp (log n / (8192 * iterLog (s+1) n)))
def bellError (h n : ℕ) := exp (-(rate h * (log n)^2))

theorem grows_remainder (h : ℕ) :
    Tendsto (remainder h) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (M * stride h)] with n hn
  have l := (Nat.le_div_iff_mul_le (show 0 < stride h by unfold stride; omega)).mpr hn
  rw [remainder_eq]
  exact l.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _))

theorem shorter (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, remainder h n ≤ k → blockError 1 k ≤ bellError h n := by
  filter_upwards [(grows_remainder h).eventually
      (eventually_ge_atTop (2*stride h)),
    (grows_remainder h).eventually ((iter_grows 2).eventually (eventually_ge_atTop 200000)),
    (grows_remainder h).eventually ((iter_grows 1).eventually (eventually_ge_atTop (4*rate h))),
    eventually_gt_atTop 0] with n large x y pn
  intro k lk
  let m := remainder h n
  have hd : 0 < stride h := by unfold stride; omega
  have pm : 0 < m := by unfold m; omega
  have pk : 0 < k := by omega
  have ng : n ≤ k^2 := by
    have lim := Nat.lt_mul_div_succ n hd
    have lk' := lk
    rw [remainder_eq] at lk'
    have l : n / stride h ≤ k :=
      (Nat.le_mul_of_pos_left _ (show 0 < 4*h+2 by omega)).trans
        ((Nat.le_add_right _ _).trans lk')
    nlinarith [Nat.mul_le_mul_left (stride h) l]
  have up : log n ≤ 2 * log k := by
    have a := log_le_log (show (0:ℝ) < n by positivity)
      (show (n:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast ng)
    rw [log_pow] at a
    norm_num at a
    exact a
  have mono : log m ≤ log k := log_le_log (by positivity) (by exact_mod_cast lk)
  change 4 * rate h ≤ log m at y
  change 200000 ≤ log (log m) at x
  have py : 0 < log m := lt_of_lt_of_le (by have := rate_pos h; positivity) y
  have pl := py.trans_le mono
  have big := x.trans (log_le_log py mono)
  let t := log (log k)
  change 200000 ≤ t at big
  have e : exp t = log k := exp_log pl
  have four : 4*t ≤ log k / (8192*t) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have f := pow_div_factorial_le_exp t (by linarith) 3
    norm_num [Nat.factorial] at f
    rw [e] at f
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg t)]
  have ln : 0 ≤ log n := log_nonneg (by exact_mod_cast pn)
  have t1 := exp_le_exp.mpr four
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,e] at t1
  unfold blockError bellError
  rw [exp_le_exp,neg_le_neg_iff]
  have l1 : 1 ≤ log k := by linarith [log_le_self pl.le]
  apply le_trans _ t1
  have s := pow_le_pow_left₀ ln up 2
  have z : 4*rate h ≤ log k ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left s (rate_pos h).le,
    mul_le_mul_of_nonneg_right z (sq_nonneg (log k))]

theorem total_error (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * blockError 1 (remainder h n) +
      blockError 1 (remainder h n+1) + bellError h n ≤ exp (-(rate h / 2 * (log n)^2)) := by
  have pos := rate_pos h
  filter_upwards [shorter h,(iter_grows 1).eventually (eventually_ge_atTop (8 / rate h)),
    (iter_grows 1).eventually (eventually_ge_atTop 1)] with n step hx hy
  change 8 / rate h ≤ log n at hx
  change 1 ≤ log n at hy
  have b : 8 ≤ log n * rate h := (div_le_iff₀ pos).mp hx
  have c : 8 ≤ rate h * log n ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show log n ≤ log n ^ 2 by nlinarith) pos.le]
  apply le_trans (b := 4*bellError h n)
  · linarith [step _ le_rfl,step _ (Nat.le_succ _)]
  · unfold bellError
    nth_rw 1 [← exp_log (by norm_num : (0:ℝ) < 4)]
    rw [← exp_add,exp_le_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end WideOR.Upper
