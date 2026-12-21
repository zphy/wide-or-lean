import WideOR.Upper.Coherent
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace WideOR.Upper

variable {Y Z K : Type} [Fintype Y] [Fintype Z] [Fintype K]

/-- A computational-basis permutation with unit phases. -/
def kick (σ : Equiv.Perm K) (φ : K → ℂ) (unit : ∀ j, ‖φ j‖ = 1) : Test K where
  toFun v := WithLp.toLp 2 fun i => φ i * v (σ i)
  invFun v := WithLp.toLp 2 fun i => (φ (σ.symm i))⁻¹ * v (σ.symm i)
  map_add' := by
    intro v w; apply PiLp.ext; intro j; exact mul_add _ _ _
  map_smul' := by
    intro c v; apply PiLp.ext; intro j
    change φ j * (c * v (σ j)) = c * (φ j * v (σ j))
    ring
  left_inv := by
    intro v; apply PiLp.ext; intro j
    change (φ (σ.symm j))⁻¹ * (φ (σ.symm j) * v (σ (σ.symm j))) = v j
    rw [Equiv.apply_symm_apply,inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [unit]; norm_num))]
  right_inv := by
    intro v; apply PiLp.ext; intro j
    change φ j * ((φ (σ.symm (σ j)))⁻¹ * v (σ.symm (σ j))) = v j
    rw [Equiv.symm_apply_apply,mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [unit]; norm_num))]
  norm_map' := by
    intro v
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    change ∑ i, ‖φ i * v (σ i)‖^2 = _
    simp only [norm_mul,unit,one_mul]
    exact Equiv.sum_comp σ (fun i => ‖v i‖^2)

def flat (Y : Type) [Fintype Y] (z : Z) : Vec (Y × Z) :=
  WithLp.toLp 2 fun i => if i.2 = z then ((Real.sqrt (Fintype.card Y) : ℝ) : ℂ)⁻¹ else 0

theorem entry_inner (i : K) (v : Vec K) : ⟪ket i 1,v⟫_ℂ = v i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply,ket_apply]

omit [Fintype Z] in
theorem flat_apply (z : Z) (y : Y) (i : Z) : flat Y z (y,i) =
    if i = z then ((Real.sqrt (Fintype.card Y) : ℝ) : ℂ)⁻¹ else 0 := rfl

theorem flat_norm [Nonempty Y] (z : Z) : ‖flat Y z‖ = 1 := by
  have pos : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  have col (y : Y) : ∑ i, ‖flat Y z (y,i)‖^2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [sum_eq_single z]
    · rw [flat_apply, if_pos rfl, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        inv_pow,sq_abs,Real.sq_sqrt pos.le]
    · intro i _ h; simp [flat_apply,h]
    · simp
  simp only [col,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ pos.ne',Real.sqrt_one]

/-- Existence of a unitary preparing the required single column. For
the overlap only this column matters. This reflection is not a cost model. -/
theorem prepare_flat (y : Y) (z : Z) :
    ∃ H : Test (Y × Z), H (ket (y,z) 1) = flat Y z := by
  letI : Nonempty Y := ⟨y⟩
  let v := ket (y,z) 1
  let w := flat Y z
  let R := (ℂ ∙ (v-w))ᗮ.reflection
  have h : ⟪v,w⟫_ℂ = ⟪w,v⟫_ℂ := by
    rw [← inner_conj_symm w v]
    simp [v,w,entry_inner,flat_apply]
  have n : ‖v‖ = ‖w‖ := by simp [v,w,ket,flat_norm]
  have a : R (v-w) = -(v-w) := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have b : R (v+w) = v+w := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_add_left,
        inner_sub_right,inner_sub_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,n,h]
    abel
  refine ⟨R,?_⟩
  change R v = w
  have c := congrArg₂ (· + ·) b a
  rw [map_add,map_sub] at c
  have e : (2:ℂ) • R v = (2:ℂ) • w := by
    rw [two_smul,two_smul]
    calc
      _ = R v + R w + (R v - R w) := by abel
      _ = _ := c
      _ = _ := by abel
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) e

def mean (f : Y → ℂ) := (∑ i, f i) / (Fintype.card Y : ℂ)

/-- The reference label y stays fixed and z measures the XOR of the
active and reference halves. A nonzero net shift gives zero overlap. -/
theorem overlap (y : Y) (z : Z) (H : Test (Y × Z)) (prep : H (ket (y,z) 1) = flat Y z)
    (σ : Equiv.Perm Z) (φ : Y × Z → ℂ) (unit : ∀ i, ‖φ i‖ = 1) :
    ret ((H.trans (kick (Equiv.prodCongr (Equiv.refl Y) σ) φ unit)).trans H.symm) (y,z) =
      mean (fun i => if σ z = z then φ (i,z) else 0) := by
  let M := kick (Equiv.prodCongr (Equiv.refl Y) σ) φ unit
  change H.symm (M (H (ket (y,z) 1))) (y,z) = _
  rw [← entry_inner, ← H.inner_map_map, H.apply_symm_apply,prep,
      PiLp.inner_apply,Fintype.sum_prod_type]
  have eq (i : Y) (j : Z) : M (flat Y z) (i,j) = φ (i,j) * flat Y z (i,σ j) := rfl
  rw [mean, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single z]
  · have sq : ((Real.sqrt (Fintype.card Y) : ℝ) : ℂ) ^ 2 = Fintype.card Y := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))
    rw [RCLike.inner_apply,eq,flat_apply,flat_apply,if_pos rfl,map_inv₀,Complex.conj_ofReal]
    split
    · rw [mul_assoc,← sq, ← inv_pow, pow_two]
    · simp
  · intro j _ ne
    rw [flat_apply,if_neg ne,inner_zero_left]
  · simp

end WideOR.Upper
