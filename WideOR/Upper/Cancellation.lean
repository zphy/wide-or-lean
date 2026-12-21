import WideOR.Upper.FanLayers

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Layers

variable {D Y X : Type} [Fintype D] [Fintype Y] [Fintype X]

/-- A common change on the driver labels cancels around an operation
on the remaining registers. The coefficients can include data phases. -/
def Related (e : X → D) (g : D → X → ℂ) (P Q : Test (D × Y)) : Prop :=
  ∀ (v : Vec (D × Y)) d, slice (P v) d = ∑ x, g d x • slice (Q v) (e x)

theorem cancel {e : X → D} {g : D → X → ℂ} {P Q : Test (D × Y)}
    (rel : Related e g P Q) (M : Test (D × Y)) (U : Test Y)
    (uniform : ∀ v d, slice (M v) d = U (slice v d)) :
    sandwich P M = sandwich Q M := by
  apply LinearIsometryEquiv.ext; intro v
  change P.symm (M (P v)) = Q.symm (M (Q v))
  apply P.injective
  rw [P.apply_symm_apply]
  apply PiLp.ext; rintro ⟨d,y⟩
  have h : slice (M (P v)) d = slice (P (Q.symm (M (Q v)))) d := by
    rw [uniform,rel,rel,Q.apply_symm_apply,map_sum]
    simp only [map_smul,uniform]
  exact congrArg (fun z : Vec Y => z y) h

theorem surrounds {e : X → D} {g : D → X → ℂ} {P Q : Test (D × Y)}
    (rel : Related e g P Q) (A : Test (D × Y)) (M : Test (D × Y)) (U : Test Y)
    (uniform : ∀ v d, slice (M v) d = U (slice v d)) :
    Related e g ((A.trans P).trans M) ((A.trans Q).trans M) := by
  intro v d
  simp only [LinearIsometryEquiv.trans_apply,uniform]
  rw [rel,map_sum]
  simp only [map_smul]

variable {T K : Type} [Fintype T] [Fintype K]

def arrange : (Bool × T × K) ≃ K × Bool × T where
  toFun | (a,t,k) => (k,a,t)
  invFun | (k,a,t) => (a,t,k)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cancel_seed {e : X → D} {g : D → X → ℂ} {P Q : Test (D × Bool × T × K)}
    (rel : Related e g P Q) (M : Test (K × Bool × T)) :
    sandwich P (wire seedWires M) = sandwich Q (wire seedWires M) := by
  apply cancel rel _ (((pull arrange.symm).trans M).trans (pull arrange))
  intro v d; rfl

def spreadOut (T : Type) [Fintype T] (W : Test K) : Test (D × Bool × T × K) :=
  preTest (fun _ => W)

theorem wrap {e : X → D} {g : D → X → ℂ} {P : Test (D × Bool × T × K)}
    (V : D → Test K) (H : Test K)
    (rel : Related e g P (preTest V)) :
    Related e g (((spreadOut T H).trans P).trans (spreadOut T H.symm))
      (preTest (fun d => sandwich H (V d))) := by
  exact surrounds rel (spreadOut T H) (spreadOut T H.symm)
    (withSpare Bool (withSpare T H.symm)) (fun _ _ => rfl)

end WideOR.Upper.Layers
