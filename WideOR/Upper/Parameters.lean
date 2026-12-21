import WideOR.Upper.Phase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

open Filter Real
noncomputable section
namespace WideOR.Upper

def iterLog : ℕ → ℝ → ℝ
  | 0 => id
  | s+1 => fun x => log (iterLog s x)

theorem iter_grows (s : ℕ) :
    Tendsto (fun n : ℕ => iterLog s n) atTop atTop := by
  induction s with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ s ih => exact tendsto_log_atTop.comp ih

theorem iter_le (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, iterLog (s+1) n ≤ log n := by
  induction s with
  | zero => exact Eventually.of_forall fun n => le_rfl
  | succ s ih =>
    filter_upwards [ih,(iter_grows (s+1)).eventually (eventually_ge_atTop 0)] with n le pos
    exact (log_le_self pos).trans le

theorem log2 : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have lo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at lo
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Integer division and integer logarithms suffice for the graph search. -/
def radius (n a : ℕ) := Nat.log a n / 256

theorem radius_bounds {n a : ℕ} (ha : 1 < a) (_hn : 0 ≤ log n) :
    256 * (radius n a : ℝ) * log a ≤ log n ∧
      log n ≤ 256 * ((radius n a : ℝ) + 1) * log a := by
  have pos := log_pos (show (1:ℝ) < a by exact_mod_cast ha)
  by_cases h : n = 0
  · subst n; simp [radius]; positivity
  have pa : 0 < a := by omega
  have pn : 0 < n := by omega
  have lo : a^(256 * radius n a) ≤ n := by
    apply le_trans _ (Nat.pow_log_le_self a h)
    exact Nat.pow_le_pow_right pa (Nat.mul_div_le _ _)
  have hi : n < a^(256 * (radius n a + 1)) := by
    apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self ha n)
    exact Nat.pow_le_pow_right pa (Nat.lt_mul_div_succ _ (by decide : 0 < 256))
  have low := log_le_log (by positivity : (0:ℝ) < (a:ℝ)^(256 * radius n a))
    (by exact_mod_cast lo : (a:ℝ)^(256 * radius n a) ≤ n)
  have high := log_le_log (by positivity : (0:ℝ) < n)
    (by exact_mod_cast hi.le : (n:ℝ) ≤ (a:ℝ)^(256 * (radius n a + 1)))
  rw [log_pow] at low high
  push_cast at low high
  exact ⟨low,high⟩

theorem slack {n a r : ℕ} (ha : 1 < a) (hr : 1 ≤ r)
    (lo : 256 * (r : ℝ) * log a ≤ log n) (hn : 0 < n) :
    a^(128*r) < n := by
  have pos := log_pos (show (1:ℝ) < a by exact_mod_cast ha)
  have pr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have pa : 0 < a := by omega
  suffices (a:ℝ)^(128*r) < n by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  push_cast
  nlinarith

theorem block_error {n b r : ℕ} {x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hr : (8:ℝ) ≤ r) (tiny : 8 * log b ≤ r)
    (hi : log n ≤ 1024 * (r:ℝ) * x) (_hn : 0 ≤ log n) :
    2 * exp (-(π^2 * (↑(2^r : ℕ) : ℝ) / (8 * (b:ℝ)^2))) ≤
      exp (-exp (log n / (8192*x))) := by
  let t := log n / (8192*x)
  have ht : t ≤ (r:ℝ)/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have tp : 0 ≤ t := by unfold t; positivity
  have e : 2 * (b:ℝ)^2 * exp t ≤ (2:ℝ)^r := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_exp,log_pow,log_pow]
    push_cast
    nlinarith [log2.1,log2.2]
  have pi : 8 ≤ π^2 := by nlinarith [pi_gt_three]
  have huge : 2 * exp t ≤ π^2 * (↑(2^r : ℕ) : ℝ) / (8 * (b:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right pi (by positivity : 0 ≤ (2:ℝ)^r)]
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
  change _ ≤ -exp t
  linarith [log2.2,one_le_exp_iff.mpr tp]


def bitsNeeded (k : ℕ) := Nat.log 2 k + 1

def iterBits : ℕ → ℕ → ℕ
  | 0,n => n
  | j+1,n => bitsNeeded (iterBits j n)

theorem iter_step (j n : ℕ) : iterBits j (bitsNeeded n) = iterBits (j+1) n := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterBits,ih,← iterBits]

theorem bits_mono : Monotone bitsNeeded :=
  fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _

theorem iter_mono (j : ℕ) : Monotone (iterBits j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => bits_mono (ih h)

theorem bits_le {n : ℕ} (hn : 1 ≤ n) : bitsNeeded n ≤ n :=
  Nat.log_lt_self 2 (by omega)

theorem iter_small (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ iterBits j n ∧ iterBits j n ≤ n := by
  induction j with
  | zero => exact ⟨hn,le_rfl⟩
  | succ j ih => exact ⟨Nat.succ_pos _,(bits_le ih.1).trans ih.2⟩

theorem bits_log (n : ℕ) (pos : 1 ≤ n) : (bitsNeeded n : ℝ) ≤ 2 * log n + 1 := by
  have lo := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have e := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n))
    (by exact_mod_cast lo : (2:ℝ)^(Nat.log 2 n) ≤ n)
  rw [log_pow] at e
  unfold bitsNeeded
  push_cast
  nlinarith [log2.1,Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

theorem iter_compare (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (iterBits j n : ℝ) ≤ 4^j * iterLog j n := by
  induction j with
  | zero => exact Eventually.of_forall (fun n => by simp [iterBits,iterLog])
  | succ j ih =>
    filter_upwards [ih,eventually_ge_atTop 1,
      (iter_grows j).eventually (eventually_gt_atTop 0),
      (iter_grows (j+1)).eventually (eventually_ge_atTop (2*log (4^j)+1))]
      with n bound hn hl huge
    have p := (iter_small j hn).1
    have e := log_le_log (by exact_mod_cast (show 0 < iterBits j n from p)) bound
    rw [log_mul (by positivity) hl.ne'] at e
    have h4 : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
    have hlog := log_nonneg h4
    change 2*log (4^j)+1 ≤ log (iterLog j n) at huge
    rw [iterBits,iterLog,pow_succ]
    have hp : 0 ≤ log (iterLog j n) := by linarith
    nlinarith [bits_log _ p,mul_le_mul_of_nonneg_right h4 hp]

def width (s n : ℕ) := 2 ^ bitsNeeded (iterBits s n)
def blocks (s n : ℕ) := n / width s n + 1

theorem iter_lower (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, iterLog s n ≤ iterBits s n := by
  induction s with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ s ih =>
    filter_upwards [ih,(iter_grows s).eventually (eventually_gt_atTop 0)] with n low pos
    have size : iterBits s n < 2^bitsNeeded (iterBits s n) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have upper : iterLog s n ≤ (2:ℝ)^bitsNeeded (iterBits s n) :=
      low.trans (by exact_mod_cast size.le)
    have t := log_le_log pos upper
    rw [log_pow] at t
    rw [iterBits,iterLog]
    exact t.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left log2.2 (Nat.cast_nonneg (α := ℝ) (bitsNeeded (iterBits s n))))

theorem width_bounds (s : ℕ) : ∀ᶠ n : ℕ in atTop,
    iterLog s n ≤ width s n ∧ (width s n : ℝ) ≤ 2 * 4^s * iterLog s n := by
  filter_upwards [iter_lower s,iter_compare s,eventually_ge_atTop 1] with n l u hn
  have lo : iterBits s n < width s n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hi : width s n ≤ iterBits s n * 2 := by
    unfold width bitsNeeded
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.ne_of_gt (iter_small s hn).1))
  refine ⟨l.trans (by exact_mod_cast lo.le),?_⟩
  have a : (width s n : ℝ) ≤ iterBits s n * (2:ℝ) := by exact_mod_cast hi
  linarith

theorem block_room {b n r : ℕ} (hb : 0 < b) (hr : 1 ≤ r) (big : (6*b)^(128*r) < n) :
    (b*3) * (2*(b*3))^(4*r+3) < n/b+1 := by
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    _ ≤ (6*b) * (6*b)^(4*r+3) * (6*b) := by
      have e : 2 * (b * 3) = 6*b := by omega
      rw [e]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = (6*b)^(4*r+3+2) := by rw [pow_succ,pow_succ]; ring
    _ ≤ (6*b)^(128*r) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := big.le

theorem block_parameters (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ b m r : ℕ, b = width (s+1) n ∧ m = blocks (s+1) n ∧
      0 < b ∧ n ≤ m*b ∧ (b*3) * (2*(b*3))^(4*r+3) < m ∧
      2 * exp (-(π^2 * (↑(2^r : ℕ) : ℝ) / (8 * (b:ℝ)^2))) ≤
      exp (-exp (log n / (8192 * iterLog (s+2) n))) := by
  filter_upwards [iter_le s,(iter_grows (s+1)).eventually (eventually_ge_atTop 24),
    width_bounds (s+1),(iter_grows (s+1)).eventually (eventually_ge_atTop (12 * 4^(s+1))),
    (iter_grows (s+2)).eventually (eventually_ge_atTop 100000),eventually_gt_atTop 0]
    with n ub hl wh threshold hx hn
  let L := iterLog (s+1) n
  let x := log L
  change 100000 ≤ x at hx
  change 24 ≤ L at hl
  change L ≤ log n at ub
  let b := width (s+1) n
  let r := radius n (6*b)
  have h : L ≤ b ∧ (b:ℝ) ≤ 2 * 4^(s+1)*L := wh
  change 12 * 4^(s+1) ≤ L at threshold
  have hb : 0 < b := by exact_mod_cast (by linarith [h.1] : (0:ℝ) < b)
  have lx : log (↑(6*b : ℕ)) ≤ 2*x := by
    have lt : (↑(6*b : ℕ) : ℝ) ≤ L^2 := by push_cast; nlinarith [h.2,mul_le_mul_of_nonneg_right threshold (by linarith : 0 ≤ L)]
    have le := log_le_log (by positivity) lt
    rw [log_pow] at le
    norm_num at le
    push_cast
    exact le
  have ly : log b ≤ 2*x := (log_le_log (by positivity) (by exact_mod_cast
    (show b ≤ 6*b by omega))).trans lx
  have lp : 0 ≤ log n := by linarith
  obtain ⟨lo,hi⟩ := radius_bounds (by omega : 1 < 6*b) lp
  have ub' : log n ≤ 512 * ((r:ℝ)+1) * x := hi.trans (by
    change 256 * ((r:ℝ)+1) * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left lx (by positivity : 0 ≤ (r:ℝ)+1)])
  have huge : 10000*x^2 ≤ log n := by
    have c := pow_div_factorial_le_exp x (by linarith) 3
    norm_num [Nat.factorial] at c
    rw [show exp x = L from exp_log (by linarith)] at c
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have rr : 16*x ≤ (r:ℝ) := by
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right bad (by linarith : 0 < x)]
  have pr : 1 ≤ r := by exact_mod_cast (by linarith : (1:ℝ) ≤ r)
  refine ⟨b,n/b+1,r,rfl,rfl,hb,?_,block_room hb pr (slack (by omega) pr lo hn),?_⟩
  · rw [mul_comm]; exact (Nat.lt_mul_div_succ n hb).le
  · exact block_error (x := x) hb (by linarith) (by linarith) (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_right rr (by linarith : 0 ≤ x)]) lp

end WideOR.Upper
