import WideOR.Upper.Hadamard
import WideOR.Upper.Compression

noncomputable section
open Real Finset
open scoped Classical
namespace WideOR.Upper

variable {A : Type} [Fintype A] [decA : DecidableEq A]

/-- Each mask contributes a controlled phase between the subset XOR
and the answer in the Hadamard basis. -/
def maskPhase (y : A → Bool) : ℂ :=
  ∏ z : A → Bool, cis (2*π*(xorValue y z : ℝ) / 2^Fintype.card A)

theorem mask_sign (y : A → Bool) :
    maskPhase y = if y = (fun _ => false) then 1 else -1 := by
  have eq (s : Finset (A → Bool)) :
      ∏ z ∈ s, cis (2*π*(xorValue y z : ℝ) / 2^Fintype.card A) =
        cis (π * (2*(∑ z ∈ s, xorValue y z) : ℕ) / 2^Fintype.card A) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha,ih,← cis_add,sum_insert ha]
      congr 1
      push_cast
      ring
  unfold maskPhase
  rw [eq]
  have id : 2 * (∑ z : A → Bool, xorValue y z) =
      if y = (fun _ => false) then 0 else 2^Fintype.card A := by
    have alt := fourier_or y
    have unique : decA = fun i j => Classical.propDecidable (i = j) :=
      Subsingleton.elim _ _
    rw [unique]
    exact alt
  rw [id]
  split
  · simp
  · push_cast
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact Complex.exp_pi_mul_I

def maskKick (y : A → Bool) : Test Bool :=
  kick (Equiv.refl Bool) (fun a => if a then maskPhase y else 1) (by
    intro a; cases a <;> simp [mask_sign]; split <;> simp)

def maskAnswer (y : A → Bool) := sandwich H (maskKick y)

theorem mask_action (y : A → Bool) (v : Vec Bool) (a : Bool) :
    maskAnswer y v a = v (if y = (fun _ => false) then a else !a) := by
  change (∑ b, hentry a b * ((if b then maskPhase y else 1) *
    ∑ c, hentry b c * v c)) = _
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2:ℂ)⁻¹ := by rw [inv_pow,h]
  rw [mask_sign]
  by_cases e : y = (fun _ => false) <;> cases a <;>
    simp [e,hentry] <;> ring_nf <;> rw [r] <;> ring

def subsetOR (A : Type) [Fintype A] [DecidableEq A] : Test (Bool × (A → Bool)) :=
  let e := Equiv.prodComm Bool (A → Bool)
  ((pull e.symm).trans (branches maskAnswer)).trans (pull e)

theorem subset_correct :
    subsetOR A = probeFlip (fun _ : A => false) := by
  apply LinearIsometryEquiv.ext; intro v
  apply PiLp.ext; rintro ⟨a,y⟩
  change maskAnswer y (WithLp.toLp 2 fun b => v (b,y)) a = _
  rw [mask_action]
  change v (if y = (fun _ => false) then a else !a,y) =
    v (@ite Bool (y = fun _ => false) (Classical.propDecidable _) a (!a),y)
  by_cases h : y = (fun _ => false) <;> simp [h]

end WideOR.Upper
