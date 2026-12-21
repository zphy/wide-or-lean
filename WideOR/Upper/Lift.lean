import WideOR.Upper.Register

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

variable {K R D Ω : Type} [Fintype K] [Fintype D] [Fintype R] [Fintype Ω]

def Fresh (o : K) (v : Vec (D × Bool × K)) :=
  ∀ d a k, k ≠ o → v (d,a,k) = 0

def Accurate (F : Test (D × Bool × K)) (zero : D) (o : K) (ε : ℝ) :=
  ∀ v, Fresh o v → dist (F v) (exactFlip zero K v) ≤ ε * ‖v‖

theorem unit_bound {I : Type} [Fintype I] (U V : Test I) (P : Vec I → Prop)
    (stable : ∀ (c : ℂ) v, P v → P (c • v)) {ε : ℝ}
    (onUnit : ∀ v, P v → ‖v‖ = 1 → dist (U v) (V v) ≤ ε) :
    ∀ v, P v → dist (U v) (V v) ≤ ε * ‖v‖ := by
  intro v hv
  by_cases z : v = 0
  · simp [z]
  have pos := norm_pos_iff.mpr z
  let c := (‖v‖ : ℂ)⁻¹
  have a : ‖c‖ = ‖v‖⁻¹ := by simp [c]
  have h := onUnit _ (stable c v hv) (by rw [norm_smul,a,inv_mul_cancel₀ pos.ne'])
  rw [dist_eq_norm,map_smul,map_smul,← smul_sub,norm_smul,a,inv_mul_le_iff₀ pos] at h
  rw [dist_eq_norm,mul_comm]
  exact h

theorem clean_block {W : D → Test K} {zero : D} {o : K} {ε : ℝ}
    (h : Clean W zero o ε) : Accurate (cleanOp W o) zero o ε := by
  apply unit_bound _ _ (Fresh o)
  · intro c v hv d a k hk
    simp [hv d a k hk]
  intro v hv norm
  let u := fun d a => v (d,a,o)
  have piece (d : D) (a : Bool) : slice (slice v d) a = ket o (u d a) := by
    apply PiLp.ext; intro k
    change v (d,a,k) = _
    by_cases e : k = o
    · simp [u,e]
    · rw [ket_apply,if_neg e]; exact hv d a k e
  have nu : ∑ d, ∑ a, ‖u d a‖^2 = 1 := by
    have e := (slices_norm v).symm
    simp only [slices_norm (slice v _),piece] at e
    simpa only [ket,PiLp.norm_single,norm,one_pow] using e
  have eq (d : D) (a : Bool) :
      slice (slice (cleanOp W o v) d) a = cleanRun (W d) o (u d) a := by
    change (W d).symm (WithLp.toLp 2 fun i =>
      (W d) (slice (slice v d) (if i = o then a else !a)) i) = _
    simp only [piece]; rfl
  have ideal (d : D) (a : Bool) :
      slice (slice (exactFlip zero K v) d) a = ket o (u d (if d = zero then a else !a)) :=
    piece d (if d = zero then a else !a)
  have split (z w : Vec (D × Bool × K)) :
      ‖z-w‖^2 = ∑ d, ∑ a, ‖slice (slice z d) a - slice (slice w d) a‖^2 := by
    rw [slices_norm]
    apply sum_congr rfl; intro d _
    rw [slices_norm]
    rfl
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),split]
  simp only [eq,ideal]
  exact h u nu

/-- Tensoring a clean guarantee with an arbitrary untouched reference.
Only the scratch coordinate needs to be initialized. -/
theorem lift_bound {F : Test (D × Bool × K)} {zero : D} {o : K} {ε : ℝ}
    (good : Accurate F zero o ε) (pos : 0 ≤ ε)
    (e : Ω ≃ R × D × Bool × K) (v : Vec Ω)
    (fresh : ∀ r, Fresh o (part e v r)) :
    dist (wire e F v) (wire e (exactFlip zero K) v) ≤ ε * ‖v‖ := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [part_dist e,mul_pow,← (pull e.symm).norm_map v,slices_norm,mul_sum]
  apply sum_le_sum
  intro r _
  rw [part_wire,part_wire,← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (good _ (fresh r)) _

theorem wire_inverse (e : Ω ≃ R × K) (W : Test K) :
    (wire e W).symm = wire e W.symm := rfl

theorem wire_twice (e : Ω ≃ R × K) (W : Test K) (inv : Function.Involutive W) :
    Function.Involutive (wire e W) := by
  intro v; apply PiLp.ext; intro i
  rw [wire_apply,part_wire,inv]
  change v (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply]

theorem symmetric {I : Type} [Fintype I] (W : Test I) (inv : Function.Involutive W) :
    W.symm = W := by
  apply LinearIsometryEquiv.ext; intro v
  exact W.injective ((W.apply_symm_apply v).trans (inv v).symm)

end WideOR.Upper
