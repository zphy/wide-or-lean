import WideOR.Upper.Oracle

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

variable {X K : Type} [Fintype X] [Fintype K]

/-- Seed initialized at o. The only middle operation here is the exact
OR controlled by the tested seed. There is no borrowed-register flag. -/
def cleanRun (W : Test K) (o : K) (v : Bool → ℂ) (a : Bool) : Vec K :=
  W.symm (WithLp.toLp 2 fun i => W (ket o (v (if i = o then a else !a))) i)

def Clean (W : X → Test K) (zero : X) (o : K) (tol : ℝ) : Prop :=
  ∀ v : X → Bool → ℂ, (∑ x, ∑ a, ‖v x a‖^2) = 1 →
    Real.sqrt (∑ x, ∑ a, ‖cleanRun (W x) o (v x) a -
      ket o (v x (if x = zero then a else !a))‖^2) ≤ tol

theorem clean_of_coherent (W : X → Test K) (zero : X) (o : K) {tol : ℝ}
    (h : Coherent W zero o tol) : Clean W zero o tol := by
  intro v hv
  let w := fun x a => ket o (v x a)
  have norm : ∑ x, ∑ a, ‖w x a‖^2 = 1 := by simpa only [w,ket,PiLp.norm_single] using hv
  have eq (x : X) (a : Bool) :
      cleanRun (W x) o (v x) a = (W x).symm (middle (W x) o (w x) false a) := by
    unfold cleanRun
    congr 1
    apply PiLp.ext; intro i
    by_cases e : i = o <;> simp [middle,prepare,w,e]
  have ideal0 (x : X) (a : Bool) :
      ket o (v x (if x = zero then a else !a)) =
      (W x).symm (expected (W x) o (w x) (decide (x ≠ zero)) false a) := by
    by_cases e : x = zero <;> simp [expected,prepare,w,e]
  have step (x : X) := preserve (W x) o (middle (W x) o (w x))
    (expected (W x) o (w x) (decide (x ≠ zero)))
  simp only [restore] at step
  have t := h w norm
  simp only [step] at t
  have flag (x : X) := goodFlag (W x) o (w x) (decide (x ≠ zero))
  simp only [Fintype.sum_bool,flag,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add] at t
  simp only [eq,ideal0,← map_sub,LinearIsometryEquiv.norm_map,Fintype.sum_bool]
  exact t

end WideOR.Upper
