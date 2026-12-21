import WideOR.Upper.Coherent
import Mathlib.Data.Fintype.Powerset

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {K I : Type} [Fintype K] [Fintype I]

/-- Reverse the test and then XOR the nonzero indicator into the flag. -/
def undo (W : Test K) (o : K) (y : Bool → Bool → Vec K) (f a : Bool) : Vec K :=
  WithLp.toLp 2 fun i => W.symm (y (if i = o then f else !f) a) i

def ideal (o : K) (v : Bool → Vec K) (nz f a : Bool) : Vec K :=
  if f then 0 else WithLp.toLp 2 fun i => v (if nz || decide (i ≠ o) then !a else a) i

theorem restore (W : Test K) (o : K) (v : Bool → Vec K) (nz f a : Bool) :
    undo W o (expected W o v nz) f a = ideal o v nz f a := by
  apply PiLp.ext
  intro i
  by_cases h : i = o <;> cases f <;> simp [undo,expected,prepare,ideal,h]

theorem preserve (W : Test K) (o : K) (y z : Bool → Bool → Vec K) :
    ∑ f, ∑ a, ‖undo W o y f a - undo W o z f a‖^2 =
      ∑ f, ∑ a, ‖y f a - z f a‖^2 := by
  have eq (f a : Bool) : ‖y f a - z f a‖ = ‖W.symm (y f a) - W.symm (z f a)‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  conv_rhs => simp only [eq]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun f a =>
    ‖W.symm (y f a) - W.symm (z f a)‖^2)]
  apply sum_congr rfl
  intro a _
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun f i =>
    ‖(W.symm (y f a) - W.symm (z f a)) i‖^2)]
  apply sum_congr rfl
  intro i _
  by_cases h : i = o <;> simp [undo,h,add_comm]

def Coherent {X : Type} [Fintype X] (W : X → Test K) (zero : X) (o : K) (tol : ℝ) : Prop :=
  ∀ v : X → Bool → Vec K, (∑ x, ∑ a, ‖v x a‖^2) = 1 →
    Real.sqrt (∑ x, ∑ f, ∑ a, ‖undo (W x) o (middle (W x) o (v x)) f a -
      ideal o (v x) (decide (x ≠ zero)) f a‖^2) ≤ tol

theorem finish {X : Type} [Fintype X] (W : X → Test K) (zero : X) (o : K)
    {β tol : ℝ} (pos : 0 ≤ β) (err : 2*β ≤ tol)
    (id0 : W zero = LinearIsometryEquiv.refl ℂ _)
    (bias : ∀ x, x ≠ zero → ‖ret (W x) o‖ ≤ β) : Coherent W zero o tol := by
  intro v hv
  have step (x : X) := preserve (W x) o (middle (W x) o (v x))
    (expected (W x) o (v x) (decide (x ≠ zero)))
  simp only [restore] at step
  simp only [step]
  exact (coherentTest W o zero v hv (by rw [id0]; rfl) pos bias).trans err

def Certified (o : K) (r : Finset I → ℂ) (tol : ℝ) : Prop :=
  ∃ W : Finset I → Test K, W ∅ = LinearIsometryEquiv.refl ℂ _ ∧
    (∀ D, D.Nonempty → ret (W D) o = r D) ∧ Coherent W ∅ o tol

set_option maxHeartbeats 500000 in
theorem certify (o : K) (r : Finset I → ℂ) {β tol : ℝ} (pos : 0 ≤ β)
    (bound : ∀ D, D.Nonempty → ‖r D‖ ≤ β) (err : 2*β ≤ tol)
    (realize : ∀ D, ∃ T : Test K, ret T o = r D) :
    Certified o r tol := by
  choose T ht using realize
  let W := fun D => if D = ∅ then LinearIsometryEquiv.refl ℂ _ else T D
  have retW (D : Finset I) (ne : D.Nonempty) : ret (W D) o = r D := by
    simp only [W,if_neg ne.ne_empty,ht]
  refine ⟨W,by simp [W],retW,?_⟩
  apply finish W ∅ o pos err (by simp [W])
  intro x hx
  have h := nonempty_iff_ne_empty.mpr hx
  rw [retW x h]
  exact bound x h

end WideOR.Upper
