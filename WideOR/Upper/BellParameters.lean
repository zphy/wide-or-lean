import WideOR.Upper.Parameters

open Filter Real
noncomputable section
namespace WideOR.Upper

def stride (h : ℕ) := 4*h^2 + 4*h + 2
def rate (h : ℕ) := (512 * log (↑(2 * stride h : ℕ)))⁻¹ ^ 2
def perturb (r p : ℕ) : ℝ := ((2:ℝ)^(r+p))⁻¹

theorem rate_pos (h : ℕ) : 0 < rate h := by
  have a := log_pos (show (1:ℝ) < ↑(2*stride h : ℕ) by
    exact_mod_cast (show 1 < 2*stride h by unfold stride; omega))
  unfold rate
  positivity

theorem perturb_eq (r p : ℕ) : perturb r p * 2^p = ((2:ℝ)^r)⁻¹ := by
  rw [perturb,pow_add]
  field_simp

theorem bell_error {r : ℕ} (hr : 2 ≤ r) (p : ℕ) :
    2 * max ((perturb r p * 2^p)^(8*r+2*p))
      (exp (-(perturb r p ^ 2/2) * (↑(2^(8*r+2*p) : ℕ) : ℝ))) ≤
      exp (-(r:ℝ)^2) := by
  have pr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pref : 2 * exp (-2 * (r:ℝ)^2) ≤ exp (-(r:ℝ)^2) := by
    nth_rw 1 [← exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← exp_add,exp_le_exp]
    nlinarith [log2.2]
  apply le_trans _ pref
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · rw [perturb_eq]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_inv,log_pow,log_exp]
    push_cast
    have u : (r:ℝ)/2 ≤ r * log 2 := by nlinarith [log2.1]
    nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ 8*(r:ℝ)+2*p by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) r)]
  · rw [exp_le_exp]
    push_cast
    have e : perturb r p ^ 2 * 2^(8*r+2*p) = ((2:ℝ)^r)^2 * 2^(4*r) := by
      rw [perturb,show 8*r+2*p = (r+p)*2 + (r*2+4*r) by omega,
        pow_add (2:ℝ) ((r+p)*2),pow_mul (2:ℝ) (r+p) 2,
        pow_add (2:ℝ) (r*2) (4*r),pow_mul (2:ℝ) r 2]
      field_simp
    have large : (r:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    have four : (4:ℝ) ≤ 2^(4*r) := by
      exact_mod_cast (show 2^2 ≤ (2:ℕ)^(4*r) from Nat.pow_le_pow_right (by decide) (by omega))
    have t := mul_le_mul (pow_le_pow_left₀ (by positivity) large 2) four
      (by norm_num) (by positivity)
    linarith

theorem bell_room {d p n r : ℕ} (hd : 0 < d) (hp : p ≤ d) (hr : p+2 ≤ r)
    (big : (2*d)^(128*r) < n) :
    p * (2*p)^(8*(8*r+2*p)+3) < n/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  let e := 8*(8*r+2*p)+3
  have x : 1 ≤ (2*d)^e := Nat.one_le_pow _ _ (by omega)
  have y : (2*p)^e ≤ (2*d)^e := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ ((2*d) * (2*d)^e) * (2*d) := by
      apply Nat.mul_le_mul _ (by omega)
      change p*(2*p)^e + 1 ≤ _
      have z := Nat.mul_le_mul_right ((2*d)^e) (show p+1 ≤ 2*d by omega)
      rw [add_mul,one_mul] at z
      exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left p y) x) z
    _ = (2*d)^(e+2) := by rw [pow_succ,pow_succ]; ring
    _ ≤ (2*d)^(128*r) := Nat.pow_le_pow_right (by omega) (by unfold e; omega)
    _ ≤ _ := big.le


theorem bell_parameters (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∃ t : ℝ,
      (4*h^2) * (2*(4*h^2))^(8*k+3) < n / stride h ∧ 0 < t ∧ t*2^(4*h^2) ≤ 1/4 ∧
      2 * max ((t * 2^(4*h^2))^k) (exp (-(t^2/2) * (↑(2^k : ℕ) : ℝ))) ≤
        exp (-(rate h * (log n)^2)) := by
  let p := 4*h^2
  let d := stride h
  let a := 2*d
  have hd : 0 < d := by unfold d stride; omega
  have ha : 1 < a := by unfold a; omega
  have la := log_pos (show (1:ℝ) < a by exact_mod_cast ha)
  filter_upwards [(iter_grows 1).eventually
    (eventually_ge_atTop (256 * ((p:ℝ)+3) * log a)),eventually_gt_atTop 0] with n en hn
  change 256 * ((p:ℝ)+3) * log a ≤ log n at en
  have lp : 0 ≤ log n := le_trans (by positivity) en
  let r := radius n a
  obtain ⟨lo,hi⟩ := radius_bounds ha lp
  change log n ≤ 256 * ((r:ℝ)+1) * log a at hi
  have large : (p:ℝ)+2 ≤ r := by
    have y := (mul_le_mul_iff_left₀ la).mp (en.trans hi)
    linarith
  have hr : p+2 ≤ r := by exact_mod_cast large
  have huge := slack ha (by omega : 1 ≤ r) lo hn
  refine ⟨8*r+2*p,perturb r p,bell_room hd (by unfold stride; omega) hr huge,?_,?_,?_⟩
  · unfold perturb; positivity
  · rw [perturb_eq,one_div]
    apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
    exact_mod_cast (show 2^2 ≤ (2:ℕ)^r from Nat.pow_le_pow_right (by decide) (by omega))
  · apply le_trans (bell_error (by omega : 2 ≤ r) p)
    rw [exp_le_exp,neg_le_neg_iff,rate,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_mul_le_iff₀ (by positivity : 0 < 512 * log a)]
    nlinarith

end WideOR.Upper
