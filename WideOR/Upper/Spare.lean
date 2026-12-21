import WideOR.Upper.Oracle

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper
variable {K Z : Type} [Fintype K] [Fintype Z]

def slice (v : Vec (Z × K)) (z : Z) : Vec K := WithLp.toLp 2 fun i => v (z,i)

def onSlices (W : Test K) (v : Vec (Z × K)) : Vec (Z × K) :=
  WithLp.toLp 2 fun i => W (slice v i.1) i.2

omit [Fintype Z] in
theorem slice_on (W : Test K) (v : Vec (Z × K)) (z : Z) :
    slice (onSlices W v) z = W (slice v z) := rfl

theorem slices_norm (v : Vec (Z × K)) : ‖v‖^2 = ∑ z, ‖slice v z‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

/-- The incomplete final group belongs to z. It bypasses W, but the
flag and middle OR still act on the entire borrowed register. -/
def withSpare (Z : Type) [Fintype Z] (W : Test K) : Test (Z × K) where
  toFun := onSlices W
  invFun := onSlices W.symm
  left_inv := by
    intro v; apply PiLp.ext; rintro ⟨z,i⟩
    change W.symm (slice (onSlices W v) z) i = _
    rw [slice_on,W.symm_apply_apply]; rfl
  right_inv := by
    intro v; apply PiLp.ext; rintro ⟨z,i⟩
    change W (slice (onSlices W.symm v) z) i = _
    rw [slice_on,W.apply_symm_apply]; rfl
  map_add' := by
    intro v w; apply PiLp.ext; rintro ⟨z,i⟩
    change W (slice v z + slice w z) i = _
    rw [map_add]; rfl
  map_smul' := by
    intro c v; apply PiLp.ext; rintro ⟨z,i⟩
    change W (c • slice v z) i = _
    rw [map_smul]; rfl
  norm_map' := by
    intro v
    have h : ‖onSlices W v‖^2 = ‖v‖^2 := by
      rw [slices_norm,slices_norm v]
      simp only [slice_on,LinearIsometryEquiv.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem spare_return (W : Test K) (z : Z) (o : K) :
    ret (withSpare Z W) (z,o) = ret W o := by
  have e : slice (ket (z,o) 1) z = ket o 1 := by
    apply PiLp.ext; intro i
    simp [slice]
  change W (slice (ket (z,o) 1) z) o = _
  rw [e]; rfl

end WideOR.Upper
