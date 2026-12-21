import WideOR.Upper.Exact

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {T D K : Type} [Fintype T] [Fintype D] [Fintype K]

def seedWires : (D × Bool × T × K) ≃ D × K × Bool × T where
  toFun | (d,a,t,k) => (d,k,a,t)
  invFun | (d,k,a,t) => (d,a,t,k)
  left_inv _ := rfl
  right_inv _ := rfl

def preTest (W : D → Test K) : Test (D × Bool × T × K) :=
  branches fun d => withSpare Bool (withSpare T (W d))

def usingSeed (W : D → Test K) (U : Test (K × Bool × T)) :=
  sandwich (preTest W) (wire seedWires U)

theorem usingSeed_inv (W : D → Test K) (U : Test (K × Bool × T))
    (inv : Function.Involutive U) : Function.Involutive (usingSeed W U) :=
  sandwich_twice _ _ (wire_twice seedWires U inv)

theorem with_spare_clean {W : D → Test K} {zero : D} {o : K} {ε : ℝ}
    (good : Clean W zero o ε) (t : T) :
    Clean (fun d => withSpare T (W d)) zero (t,o) ε := by
  intro v unit
  have piece (d : D) (a : Bool) (u : T) :
      slice (ket (t,o) (v d a)) u = if u = t then ket o (v d a) else 0 := by
    apply PiLp.ext; intro k
    by_cases h : u = t <;> simp [slice,h]
  have pre (d : D) (a : Bool) (u : T) (k : K) :
      (withSpare T (W d)) (ket (t,o) (v d a)) (u,k) =
      if u = t then W d (ket o (v d a)) k else 0 := by
    change W d (slice (ket (t,o) (v d a)) u) k = _
    by_cases h : u = t <;> simp [piece,h]
  have run (d : D) (a : Bool) (u : T) :
      slice (cleanRun (withSpare T (W d)) (t,o) (v d) a) u =
        if u = t then cleanRun (W d) o (v d) a else 0 := by
    change (W d).symm (WithLp.toLp 2 fun k =>
      withSpare T (W d) (ket (t,o) (v d (@ite Bool ((u,k) = (t,o)) (Classical.propDecidable _) a (!a)))) (u,k)) = _
    by_cases h : u = t
    · subst u; rw [if_pos rfl]; unfold cleanRun
      congr 1; apply PiLp.ext; intro k
      by_cases e : k = o <;> simp [e,pre]
    · rw [if_neg h]
      apply (W d).injective
      rw [LinearIsometryEquiv.apply_symm_apply,map_zero]
      apply PiLp.ext; intro k; simp [pre,h]
  apply le_trans _ (good v unit)
  apply Real.sqrt_le_sqrt
  apply sum_le_sum; intro d _
  apply sum_le_sum; intro a _
  rw [slices_norm,sum_eq_single t]
  · have sub (x y : Vec (T × K)) : slice (x-y) t = slice x t - slice y t := rfl
    rw [sub,run,piece,if_pos rfl,if_pos rfl]
  · intro u _ ne
    have sub (x y : Vec (T × K)) : slice (x-y) u = slice x u - slice y u := rfl
    rw [sub,run,piece,if_neg ne,if_neg ne]; simp
  · simp

/-- If a subroutine is exact on its clean subspace then the full block
test can call it, with the returned scratch included in the error norm. -/
theorem substitute {W : D → Test K} {zero : D} {o : K} {ε : ℝ}
    (good : Clean W zero o ε) {t : T} {U : Test (K × Bool × T)}
    (spec : Accurate U o t 0) : Accurate (usingSeed W U) zero (t,o) ε := by
  intro v hv
  have fresh (d : D) : Fresh t (part seedWires (preTest W v) d) := by
    intro k a r hr
    have h : (WithLp.toLp 2 (fun i => v (d,a,r,i)) : Vec K) = 0 := by
      apply PiLp.ext; intro i; exact hv d a (r,i) (fun e => hr (congrArg Prod.fst e))
    change W d (WithLp.toLp 2 fun i => v (d,a,r,i)) k = 0
    rw [h,map_zero]; rfl
  have e := lift_bound spec le_rfl seedWires (preTest W v) fresh
  rw [zero_mul,dist_le_zero] at e
  change dist ((preTest W).symm (wire seedWires U (preTest W v))) _ ≤ _
  rw [e]
  have eq : wire seedWires (exactFlip o T) (preTest W v) =
      wire (Equiv.refl (D × Bool × T × K)) (probeFlip (t,o)) (preTest W v) := by
    apply PiLp.ext; rintro ⟨d,a,r,k⟩
    change preTest W v (d,if k = o then a else !a,r,k) =
      preTest W v (d,@ite Bool ((r,k) = (t,o)) (Classical.propDecidable _) a (!a),r,k)
    by_cases h : r = t
    · subst r; by_cases g : k = o <;> simp [g]
    · have vanish (b : Bool) : preTest W v (d,b,r,k) = 0 := fresh d k b r h
      rw [vanish,vanish]
  rw [eq]
  exact clean_block (with_spare_clean good t) v hv

end WideOR.Upper
