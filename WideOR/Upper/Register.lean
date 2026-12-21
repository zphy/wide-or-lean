import WideOR.Upper.Spare
import WideOR.Upper.Clean

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

variable {I J K R D Ω : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype R] [Fintype D] [Fintype Ω]

/-- Change the grouping of the amplitude coordinates. -/
def pull (e : I ≃ J) : Vec J ≃ₗᵢ[ℂ] Vec I where
  toFun v := WithLp.toLp 2 fun i => v (e i)
  invFun v := WithLp.toLp 2 fun j => v (e.symm j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by intro v; apply PiLp.ext; intro j; exact congrArg v.ofLp (e.apply_symm_apply j)
  right_inv := by intro v; apply PiLp.ext; intro i; exact congrArg v.ofLp (e.symm_apply_apply i)
  norm_map' := by
    intro v
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp e (fun j => ‖v j‖^2))

@[simp] theorem pull_apply (e : I ≃ J) (v : Vec J) (i : I) : pull e v i = v (e i) := rfl

/-- Direct sum, with a different unitary allowed on each control sector. -/
def branches (W : I → Test K) : Test (I × K) where
  toFun v := WithLp.toLp 2 fun i => W i.1 (slice v i.1) i.2
  invFun v := WithLp.toLp 2 fun i => (W i.1).symm (slice v i.1) i.2
  map_add' := by
    intro v w; apply PiLp.ext; rintro ⟨i,j⟩
    change W i (slice v i + slice w i) j = _
    rw [map_add]; rfl
  map_smul' := by
    intro c v; apply PiLp.ext; rintro ⟨i,j⟩
    change W i (c • slice v i) j = _
    rw [map_smul]; rfl
  left_inv := by
    intro v; apply PiLp.ext; rintro ⟨i,j⟩
    change (W i).symm (W i (slice v i)) j = _
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  right_inv := by
    intro v; apply PiLp.ext; rintro ⟨i,j⟩
    change W i ((W i).symm (slice v i)) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  norm_map' := by
    intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [slices_norm,slices_norm v]
    apply sum_congr rfl; intro i _
    change ‖W i (slice v i)‖^2 = _
    rw [LinearIsometryEquiv.norm_map]

def wire (e : Ω ≃ R × K) (W : Test K) : Test Ω :=
  ((pull e.symm).trans (withSpare R W)).trans (pull e)

def part (e : Ω ≃ R × K) (v : Vec Ω) (r : R) := slice (pull e.symm v) r

theorem wire_apply (e : Ω ≃ R × K) (W : Test K) (v : Vec Ω) (i : Ω) :
    wire e W v i = W (part e v (e i).1) (e i).2 := rfl

theorem part_apply (e : Ω ≃ R × K) (v : Vec Ω) (r : R) (k : K) :
    part e v r k = v (e.symm (r,k)) := rfl

theorem part_wire (e : Ω ≃ R × K) (W : Test K) (v : Vec Ω) (r : R) :
    part e (wire e W v) r = W (part e v r) := by
  apply PiLp.ext; intro i
  rw [part_apply,wire_apply,Equiv.apply_symm_apply]

theorem part_dist (e : Ω ≃ R × K) (v w : Vec Ω) :
    dist v w ^ 2 = ∑ r, dist (part e v r) (part e w r) ^ 2 := by
  simp only [dist_eq_norm]
  rw [← (pull e.symm).norm_map (v-w),slices_norm]
  rfl

/-- Run W, a middle operation M, then W inverse. -/
def sandwich (W M : Test K) := (W.trans M).trans W.symm

theorem sandwich_twice (W M : Test K) (h : Function.Involutive M) :
    Function.Involutive (sandwich W M) := by
  intro v
  change W.symm (M (W (W.symm (M (W v))))) = _
  rw [W.apply_symm_apply,h,W.symm_apply_apply]

def xorPerm (o : D) (S : Type) : Equiv.Perm (D × Bool × S) :=
  let f := fun p : D × Bool × S => (p.1, if p.1 = o then p.2.1 else !p.2.1,p.2.2)
  Function.Involutive.toPerm f (by
    rintro ⟨x,a,s⟩; by_cases h : x = o <;> simp [f,h])

def exactFlip (o : D) (S : Type) [Fintype S] := pull (xorPerm o S)

theorem flip_apply (o : D) (v : Vec (D × Bool × K)) (d : D) (a : Bool) (k : K) :
    exactFlip o K v (d,a,k) = v (d,if d = o then a else !a,k) := rfl

theorem flip_twice (o : D) : Function.Involutive (exactFlip o K) := by
  intro v; apply PiLp.ext; rintro ⟨d,a,k⟩
  by_cases h : d = o <;> simp [flip_apply,h]

def swapAnswer (K : Type) : (Bool × K) ≃ (K × Bool × Unit) where
  toFun p := (p.2,p.1,())
  invFun p := (p.2.1,p.1)
  left_inv _ := rfl
  right_inv _ := rfl

def probeFlip (o : K) : Test (Bool × K) :=
  ((pull (swapAnswer K).symm).trans (exactFlip o Unit)).trans (pull (swapAnswer K))

theorem probe_twice (o : K) : Function.Involutive (probeFlip o) := by
  intro v; apply PiLp.ext; rintro ⟨a,k⟩
  change v (if k = o then (if k = o then a else !a) else !(if k = o then a else !a),k) = _
  by_cases e : k = o <;> simp [e]

def cleanOp (W : D → Test K) (o : K) : Test (D × Bool × K) :=
  branches fun d => sandwich (withSpare Bool (W d)) (probeFlip o)

theorem cleanOp_twice (W : D → Test K) (o : K) : Function.Involutive (cleanOp W o) := by
  intro v; apply PiLp.ext; rintro ⟨d,a,k⟩
  exact congrArg (fun z : Vec (Bool × K) => z (a,k))
    (sandwich_twice (withSpare Bool (W d)) _ (probe_twice o) (slice v d))

end WideOR.Upper
