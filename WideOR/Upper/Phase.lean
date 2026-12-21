import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace WideOR.Upper

/-- A sharp Gaussian bound including the endpoint π/2. -/
theorem cos_gaussian (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π/2) :
    cos x ≤ exp (-(x^2/2)) := by
  let f := fun t : ℝ => exp (t^2 / 2) * cos t
  have hd (t : ℝ) : HasDerivAt f (exp (t^2/2) * (t * cos t - sin t)) t := by
    have h := ((((hasDerivAt_id' t).pow 2).div_const 2).exp).mul (hasDerivAt_cos t)
    simp only [Pi.pow_apply, Nat.cast_ofNat] at h
    convert h using 1 <;> first | rfl | ring
  have mo : AntitoneOn f (Set.Icc 0 (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    have pos := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨lt_trans (by linarith [pi_pos]) ht.1, ht.2⟩)
    have bound := le_tan ht.1.le ht.2
    rw [tan_eq_sin_div_cos, le_div_iff₀ pos] at bound
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr bound)
  have v := mo (Set.left_mem_Icc.mpr pi_div_two_pos.le) ⟨hx,hu⟩ hx
  simp [f] at v
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact v

def cis (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

theorem mean_cos (x : ℝ) : ‖(cis x + 1) / 2‖ = |cos (x/2)| := by
  have h : (cis x + 1) / 2 = cis (x/2) * (cos (x/2) : ℂ) := by
    have a : (cos (x/2) : ℂ) = (cis (x/2) + cis (-(x/2))) / 2 := by
      simp [cis, Complex.cos, neg_mul]
    rw [a, ← mul_div_assoc, mul_add, ← cis_add, ← cis_add, add_neg_cancel,
        show x/2+x/2=x by ring, cis_zero]
  rw [h,norm_mul,norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs]

variable {J Y : Type} [Fintype J] [Fintype Y]

/-- Average a tensor of independent binary probes over all bit strings. -/
def avg (f : J → Bool → ℂ) :=
  (∑ z : J → Bool, ∏ j, f j (z j)) / (2:ℂ) ^ Fintype.card J

theorem avg_eq (f : J → Bool → ℂ) :
    avg f = ∏ j, (f j true + f j false) / 2 := by
  unfold avg
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  simp [prod_div_distrib]

/-- d counts selected incidences at each parity register. -/
def parity (d : Y → ℕ) := avg fun i z => if z then (-1:ℂ) ^ d i else 1

theorem parity_even {d : Y → ℕ} (h : ∀ i, Even (d i)) : parity d = 1 := by
  rw [parity, avg_eq]
  exact prod_eq_one (fun i _ => by simp [(h i).neg_one_pow])

theorem parity_odd {d : Y → ℕ} {i : Y} (h : ¬Even (d i)) : parity d = 0 := by
  rw [parity, avg_eq]
  exact prod_eq_zero (mem_univ i) (by simp [(Nat.not_even_iff_odd.mp h).neg_one_pow])

def block (b : ℕ) (w : J → ℕ) := avg fun j z => if z then cis (π * w j / b) else 1

theorem block_bound (b : ℕ) (hb : 0 < b) (w : J → ℕ) (hw : ∀ j, w j ≤ b) :
    ‖block b w‖ ≤ exp (-(π^2 * (∑ j, (w j : ℝ)) / (8 * (b:ℝ)^2))) := by
  have pb : (0:ℝ) < b := by exact_mod_cast hb
  rw [block, avg_eq, norm_prod]
  calc
    _ ≤ ∏ j, exp (-(π^2 * (w j : ℝ) / (8 * (b:ℝ)^2))) := by
      refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro j _
      let x := π * w j / b / 2
      have lo : 0 ≤ x := by unfold x; positivity
      have hi : x ≤ π/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (div_le_iff₀ pb).mpr (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hw j) pi_pos.le)
      change ‖(cis (π * w j / b) + 1) / 2‖ ≤ _
      rw [mean_cos, abs_of_nonneg (cos_nonneg_of_mem_Icc
        (show x ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hi⟩))]
      apply (cos_gaussian x lo hi).trans
      apply exp_le_exp.mpr
      have e : x^2/2 = π^2 * (w j : ℝ)^2 / (8 * (b:ℝ)^2) := by unfold x; ring
      rw [e]
      have ww : (w j : ℝ) ≤ (w j : ℝ)^2 := by
        exact_mod_cast (show w j ≤ w j ^ 2 from Nat.le_self_pow (by decide) _)
      gcongr
    _ = _ := by rw [← Real.exp_sum, sum_neg_distrib, div_eq_mul_inv, mul_sum, sum_mul]; simp only [div_eq_mul_inv]

def phaseReturn (b : ℕ) (d : Y → ℕ) (w : J → ℕ) := parity d * block b w

/-- The dependency hypothesis is used only on the branch where no parity detects x. -/
theorem phase_bound {b t : ℕ} (hb : 0 < b) (d : Y → ℕ) (w : J → ℕ)
    (hw : ∀ j, w j ≤ b) (distance : (∀ i, Even (d i)) → t ≤ ∑ j, w j) :
    ‖phaseReturn b d w‖ ≤ exp (-(π^2 * t / (8 * (b:ℝ)^2))) := by
  unfold phaseReturn
  by_cases h : ∀ i, Even (d i)
  · rw [parity_even h, one_mul]
    apply (block_bound b hb w hw).trans
    have le : (t : ℝ) ≤ ∑ j, (w j : ℝ) := by exact_mod_cast distance h
    gcongr
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [parity_odd hi, zero_mul, norm_zero]
    exact (exp_pos _).le

end WideOR.Upper
