import WideOR.Upper.Register
import WideOR.Upper.Overlap

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace WideOR.Upper

variable {A : Type} [Fintype A]

def applyMatrix (H : A → A → ℂ) (v : Vec A) : Vec A :=
  WithLp.toLp 2 fun i => ∑ j, H i j * v j

theorem matrix_twice [DecidableEq A] (H : A → A → ℂ)
    (sq : ∀ i k, ∑ j, H i j * H j k = if i = k then 1 else 0) :
    Function.Involutive (applyMatrix H) := by
  intro v; apply PiLp.ext; intro i
  change ∑ j, H i j * ∑ k, H j k * v k = _
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,sq]
  simp

theorem matrix_inner (H : A → A → ℂ) (herm : ∀ i j, conj (H i j) = H j i)
    (v w : Vec A) : ⟪applyMatrix H v,w⟫_ℂ = ⟪v,applyMatrix H w⟫_ℂ := by
  simp only [PiLp.inner_apply,applyMatrix,RCLike.inner_apply,
    map_sum,map_mul,herm,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

def reflectionMatrix [DecidableEq A] (H : A → A → ℂ) (herm : ∀ i j, conj (H i j) = H j i)
    (sq : ∀ i k, ∑ j, H i j * H j k = if i = k then 1 else 0) : Test A where
  toFun := applyMatrix H
  invFun := applyMatrix H
  left_inv := matrix_twice H sq
  right_inv := matrix_twice H sq
  map_add' := by
    intro v w; apply PiLp.ext; intro i
    simp only [applyMatrix,WithLp.ofLp_toLp,PiLp.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c v; apply PiLp.ext; intro i
    change (∑ j, H i j * (c * v j)) = c * ∑ j, H i j * v j
    simp [mul_sum,mul_left_comm]
  norm_map' := by
    intro v
    have h := matrix_inner H herm v (applyMatrix H v)
    rw [matrix_twice H sq v,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

def hentry (a b : Bool) : ℂ :=
  if a && b then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹

theorem hpair (x z : Bool) :
    ∑ y, hentry x y * hentry y z = if x = z then 1 else 0 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have i : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2:ℂ)⁻¹ := by rw [inv_pow,h]
  cases x <;> cases z <;> simp [hentry] <;> linear_combination 2*i

def H : Test Bool := reflectionMatrix hentry
  (by intro i j; cases i <;> cases j <;> simp [hentry]) hpair

variable [DecidableEq A]

def walshEntry (x y : A → Bool) : ℂ := ∏ i, hentry (x i) (y i)

theorem walshPair (x z : A → Bool) :
    ∑ y, walshEntry x y * walshEntry y z = if x = z then 1 else 0 := by
  let f := fun i b => hentry (x i) b * hentry b (z i)
  simp only [walshEntry,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  unfold f
  simp only [hpair]
  by_cases h : x = z
  · simp [h]
  rw [if_neg h]
  obtain ⟨i,ne⟩ : ∃ i, x i ≠ z i := by
    by_contra! eq
    exact h (funext eq)
  exact prod_eq_zero (mem_univ i) (if_neg ne)

/-- The parallel tensor product of one-qubit Hadamards. -/
def walsh (A : Type) [Fintype A] [DecidableEq A] : Test (A → Bool) :=
  reflectionMatrix walshEntry (by
    intro x y; unfold walshEntry; rw [map_prod]
    apply prod_congr rfl; intro i _
    cases x i <;> cases y i <;> simp [hentry]) walshPair

theorem walsh_apply (v : Vec (A → Bool)) (x : A → Bool) :
    walsh A v x = ∑ y, walshEntry x y * v y := rfl

omit [DecidableEq A] in
theorem uniform_column (x : A → Bool) :
    walshEntry (fun _ => false) x = ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card A ∧
    walshEntry x (fun _ => false) = ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card A := by
  simp [walshEntry,hentry]

end WideOR.Upper
