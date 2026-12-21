import WideOR.Upper.Overlap
import WideOR.Upper.BellDesign
import WideOR.Upper.BlockDesign

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]

theorem mean_prod (f : A → ℂ) (g : B → ℂ) :
    mean (fun x : A × B => f x.1 * g x.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
  simp only [← mul_sum,← sum_mul]

theorem mean_tensor (f : A → B → ℂ) :
    mean (fun x : A → B => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [← Fintype.prod_sum (κ := fun _ => B) f,prod_div_distrib]
  simp

def checkPhase (d : A → ℕ) (y : A → Bool) : ℂ :=
  ∏ i, if y i then (-1:ℂ)^d i else 1

theorem checkMean (d : A → ℕ) : mean (checkPhase d) = parity d := by
  simp [mean,checkPhase,parity,avg]

theorem checkUnit (d : A → ℕ) (y : A → Bool) : ‖checkPhase d y‖ = 1 := by
  rw [checkPhase,norm_prod]
  exact prod_eq_one (fun i _ => by split <;> simp)

abbrev PhaseSeed (A B : Type) := ((A → Bool) × (B → Bool)) × Unit
def pzero (A B : Type) : PhaseSeed A B := ((fun _ => false,fun _ => false),())

theorem realizePhase (b : ℕ) (d : A → ℕ) (w : B → ℕ) :
    ∃ W : Test (PhaseSeed A B), ret W (pzero A B) = phaseReturn b d w := by
  let y := (pzero A B).1
  obtain ⟨H,prep⟩ := prepare_flat y ()
  let g := fun z : B → Bool => ∏ j, if z j then cis (Real.pi * w j / b) else 1
  let φ := fun i : PhaseSeed A B => checkPhase d i.1.1 * g i.1.2
  have unit (i : PhaseSeed A B) : ‖φ i‖ = 1 := by
    unfold φ
    rw [norm_mul,checkUnit,one_mul]
    unfold g
    rw [norm_prod]
    exact prod_eq_one (fun j _ => by split <;> simp)
  refine ⟨_,(overlap y () H prep (Equiv.refl _) φ unit).trans ?_⟩
  simp only [Equiv.refl_apply, if_true]
  change mean (fun u : (A → Bool) × (B → Bool) => checkPhase d u.1 * g u.2) = _
  rw [mean_prod,checkMean,phaseReturn]
  simp [mean,g,block,avg]

abbrev Registers (B S : Type) := B → S → Bool
abbrev BellSeed (A B S : Type) := ((A → Bool) × Registers B S) × Registers B S

def blank (B S : Type) : Registers B S := fun _ _ => false
def bzero (A B S : Type) : BellSeed A B S := ((fun _ => false,blank B S),blank B S)

def shift (u : B → S → Spin) (x : Registers B S) : Registers B S :=
  fun j i => x j i ^^ (u j i).x

omit [Fintype B] [Fintype S] in
theorem shift_twice (u : B → S → Spin) : Function.Involutive (shift u) := by
  intro x; funext j i
  simp [shift]

def bellPhase (d : A → ℕ) (u : B → S → Spin) (v : BellSeed A B S) :=
  checkPhase d v.1.1 * ∏ j, ∏ i, (u j i).amp (v.1.2 j i ^^ (shift u v.2 j i))

theorem bellUnit (d : A → ℕ) (u : B → S → Spin) (v : BellSeed A B S) :
    ‖bellPhase d u v‖ = 1 := by
  rw [bellPhase,norm_mul,checkUnit,one_mul,norm_prod]
  apply prod_eq_one
  intro j _
  rw [norm_prod]
  apply prod_eq_one
  intro i _
  unfold Spin.amp
  split_ifs <;> simp [(u j i).unit]

set_option maxHeartbeats 800000 in
/-- The two B registers are the reference string and the XOR of the
active string with the reference. The controlled permutation shifts only
the XOR register. Input and output Bell preparation are included in H. -/
theorem bellMean (d : A → ℕ) (ps : B → List (Port S)) (scale : ℝ)
    :
    let u := fun j => Port.localWord scale (ps j)
    let z := blank B S
    mean (fun w : (A → Bool) × Registers B S => @ite ℂ (shift u z = z) (Classical.propDecidable _)
      (bellPhase d u (w,z)) 0) = bellReturn scale d ps := by
  intro u z
  let σ := (shift_twice u).toPerm (shift u)
  let g := fun j (r : S → Bool) => ∏ i, (u j i).diag (r i)
  have diag (w : (A → Bool) × Registers B S) :
      (@ite ℂ (σ z = z) (Classical.propDecidable _) (bellPhase d u (w,z)) 0) =
        checkPhase d w.1 * ∏ j, g j (w.2 j) := by
    by_cases zero : ∀ j i, (u j i).x = false
    · have eq : σ z = z := by
        change shift u z = z
        funext j i; simp [shift,zero]
      rw [if_pos eq,bellPhase]
      simp [g,Spin.diag,zero,shift,z,blank]
    · push Not at zero
      obtain ⟨j,i,h⟩ := zero
      have hit : (u j i).x = true := Bool.eq_true_of_not_eq_false h
      have ne : σ z ≠ z := by
        intro e
        have l : shift u z j i = z j i := congrFun (congrFun e j) i
        simp [shift,hit,z,blank] at l
      have zg : g j (w.2 j) = 0 := prod_eq_zero (mem_univ i) (by simp [Spin.diag,hit])
      rw [if_neg ne,prod_eq_zero (mem_univ j) zg,mul_zero]
  refine (congrArg mean (funext diag)).trans ?_
  rw [mean_prod (checkPhase d) (fun r : Registers B S => ∏ j, g j (r j)),checkMean,
    mean_tensor g,bellReturn]
  apply congrArg (parity d * ·)
  have me (j : B) : mean (g j) = Port.trace scale (ps j) := by
    simp [mean,g,u,Port.trace,avg]
  simp only [me]
  symm
  apply prod_subset (subset_univ _)
  intro j _ hj
  have e : ps j = [] := by simpa [active] using hj
  rw [e,Port.trace,avg_eq]
  exact prod_eq_one (fun i _ => by simp [Port.localWord,word,Spin.identity,Spin.diag,Spin.amp])

theorem realizeBell (d : A → ℕ) (ps : B → List (Port S)) (scale : ℝ) :
    ∃ W : Test (BellSeed A B S), ret W (bzero A B S) = bellReturn scale d ps := by
  let u := fun j => Port.localWord scale (ps j)
  let y := (bzero A B S).1
  let z := blank B S
  obtain ⟨H,prep⟩ := prepare_flat y z
  let σ := (shift_twice u).toPerm (shift u)
  exact ⟨_,(overlap y z H prep σ (bellPhase d u) (bellUnit d u)).trans
    (bellMean d ps scale)⟩

end WideOR.Upper
