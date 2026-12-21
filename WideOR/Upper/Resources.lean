import WideOR.Upper.BellParameters

open Real Filter
noncomputable section
namespace WideOR.Upper

/- Numerical budgets for the block and Bell layers.
   These functions do not compile unitaries to gates. -/
def blockArity (n m : ℕ) (seed : ℝ) : ℝ :=
  2*(3*(n:ℝ)+3*m) + 2*3*(n+2*(m:ℝ)) + 2*n + 4*(2*(m:ℝ)+m) + seed

theorem block_count (n m : ℕ) (seed : ℝ) :
    blockArity n m seed = 14*n + 30*m + seed := by unfold blockArity; ring

def remainder (h n : ℕ) := n - 4*h^2 * (n / stride h)

def bellArity (h n : ℕ) (extra : ℝ) : ℝ :=
  let q : ℝ := ↑(n / stride h)
  let k : ℝ := remainder h n
  let a : ℝ := h
  2*(3*(4*a^2*q) + q*(7*a^2 + 12*a + 3*a + 8*(a-1) + 4)) +
    2*14*k + 14*(k+1) + extra

def coefficient (h : ℕ) : ℝ := 19/2 + (176*(h:ℝ)+73) / stride h

theorem small_coefficient {h : ℕ} (hh : 2 ≤ h) : coefficient h ≤ 19/2 + 44/(h:ℝ) := by
  have ph : (2:ℝ) ≤ h := by exact_mod_cast hh
  unfold coefficient stride
  push_cast
  apply add_le_add_right
  -- Clear both positive denominators.
  have : 0 < (h:ℝ) := by linarith
  field_simp
  nlinarith

theorem remainder_eq (h n : ℕ) :
    remainder h n = (4*h+2) * (n / stride h) + n % stride h := by
  have a := Nat.div_add_mod n (stride h)
  rw [show stride h = 4*h^2 + (4*h+2) by unfold stride; omega,add_mul] at a
  unfold remainder stride
  rw [show 4*h^2+4*h+2 = 4*h^2+(4*h+2) by omega]
  omega

theorem bell_count (h n : ℕ) (extra : ℝ) :
    bellArity h n extra ≤ coefficient h*n + 42*stride h + 14 + extra := by
  have hd : 0 < stride h := by unfold stride; omega
  let q : ℝ := ↑(n / stride h)
  let e : ℝ := ↑(n % stride h)
  have a : (stride h : ℝ) * q + e = n := by unfold q e; exact_mod_cast Nat.div_add_mod n (stride h)
  have b : e < stride h := by unfold e; exact_mod_cast Nat.mod_lt n hd
  have d : coefficient h * stride h = 38*(h:ℝ)^2 + 214*h + 92 := by
    rw [coefficient,add_mul,div_mul_cancel₀ _ (by positivity)]
    unfold stride
    push_cast
    ring
  have pe : 0 ≤ coefficient h * e := by unfold coefficient e; positivity
  have c := congrArg (coefficient h * ·) a
  rw [mul_add,← mul_assoc,d] at c
  unfold bellArity
  rw [remainder_eq]
  push_cast
  dsimp [q,e] at *
  linarith

theorem depth_count (h : ℕ) :
    2*9 + 3*(8+12+8) = 102 ∧
    2*(10*h^2+2*h+8) + 3*102 = 20*h^2+4*h+322 := by
  constructor <;> ring


/-- The exact seed OR is an external input. An O(m log L) charge
(including its workspace) suffices for any fixed positive iteration. -/
theorem block_budget (s : ℕ) {A ε : ℝ} (_pa : 0 ≤ A) (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ seed : ℝ,
      seed ≤ A * blocks (s+1) n * iterLog (s+2) n →
      blockArity n (blocks (s+1) n) seed ≤ (14+ε)*n ∧
      3*(blocks (s+1) n : ℝ) + seed ≤ ε*n := by
  filter_upwards [width_bounds (s+1),iter_le s,(iter_grows (s+1)).eventually (eventually_ge_atTop 1),
    (iter_grows (s+2)).eventually (eventually_ge_atTop (4*(30+A)/ε)),
    (iter_grows (s+2)).eventually (eventually_ge_atTop 1)] with n wb hl pl big hx
  let L := iterLog (s+1) n
  let x := iterLog (s+2) n
  let m := blocks (s+1) n
  let b := width (s+1) n
  change 1 ≤ x at hx
  change 1 ≤ L at pl
  have xn : x^2/2 ≤ L := by
    have t := pow_div_factorial_le_exp x (by linarith) 2
    rw [show exp x = L from exp_log (by linarith)] at t
    norm_num [Nat.factorial] at t
    exact t
  have huge : 4*(30+A) ≤ x*ε := (div_le_iff₀ pe).mp big
  have small : 2*(30 + A*x) ≤ ε*L := by
    nlinarith [mul_le_mul_of_nonneg_right huge (by linarith : 0 ≤ x),
      mul_le_mul_of_nonneg_left xn pe.le]
  have mb : (m:ℝ) * L ≤ 2*n := by
    have low : L ≤ (b:ℝ) := wb.1
    have div : (↑(n / b) : ℝ) * b ≤ n := by exact_mod_cast Nat.div_mul_le_self n b
    have ln : L ≤ n := hl.trans (log_le_self (by positivity))
    change (↑(n / b + 1 : ℕ) : ℝ) * L ≤ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (n/b))]
  intro seed cost
  change seed ≤ A * (m:ℝ) * x at cost
  have tot : 30*(m:ℝ) + seed ≤ ε*n := by
    linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left mb pe.le]
  rw [block_count]
  change 14*(n:ℝ) + 30*m + seed ≤ _ ∧ 3*(m:ℝ) + seed ≤ _
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]

end WideOR.Upper
