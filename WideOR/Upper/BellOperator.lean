import WideOR.Upper.AllLengths

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {A Y Z : Type} [Fintype A] [DecidableEq A] [Fintype Y] [Fintype Z]

def spreadFirst (Z : Type) [Fintype Z] (e : Y ≃ (A → Bool)) :=
  wire (Equiv.prodComm Y Z) (spread e)

theorem spread_flat (e : Y ≃ (A → Bool)) (y : Y) (h : e y = fun _ => false) (z : Z) :
    spreadFirst Z e (ket (y,z) 1) = flat Y z := by
  have eq (r : Z) :
      part (Equiv.prodComm Y Z) (ket (y,z) 1) r = if r = z then ket y 1 else 0 := by
    apply PiLp.ext; intro i
    by_cases hr : r = z <;> simp [part_apply,hr]
  apply PiLp.ext; rintro ⟨i,r⟩
  change spread e (part (Equiv.prodComm Y Z) (ket (y,z) 1) r) i = _
  rw [eq,flat_apply]
  split
  · rw [spread_zero e y h]
    have sq : Real.sqrt (Fintype.card Y) = Real.sqrt 2 ^ Fintype.card A := by
      rw [Fintype.card_congr e]
      simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ Fintype.card A by positivity),
        ← pow_mul,mul_comm (Fintype.card A),pow_mul,Real.sq_sqrt (by norm_num)]
    rw [sq,inv_pow,Complex.ofReal_pow]
  · rw [map_zero]; rfl

theorem changeMean {I : Type} (t v : Fintype I) (f : I → ℂ) :
    @mean I t f = @mean I v f := by cases Subsingleton.elim t v; rfl

variable {q h j : ℕ}

abbrev Ref (q h : ℕ) := (Fin (2*q) → Bool) × Registers (Fin q) (Site h)

def refOrder (q h : ℕ) : Ref q h ≃ (Fin (2*q) ⊕ Fin q × Site h → Bool) :=
  joinBits (Equiv.refl _) (Equiv.curry (Fin q) (Site h) Bool).symm

/-- In reference / XOR coordinates, the selected Pauli words act by
a basis permutation with phases. Both Hadamard layers are explicit. -/
def bellOperator (d : Fin (2*q) → ℕ) (ps : Fin q → List (Port (Site h))) (t : ℝ) :=
  let u := fun i => Port.localWord t (ps i)
  let σ := (shift_twice u).toPerm (shift u)
  sandwich (spreadFirst (Registers (Fin q) (Site h)) (refOrder q h))
    (kick (Equiv.prodCongr (Equiv.refl _) σ) (bellPhase d u) (bellUnit d u))

theorem bell_operator_return (d : Fin (2*q) → ℕ) (ps : Fin q → List (Port (Site h))) (t : ℝ) :
    ret (bellOperator d ps t) (bzero _ _ _) = bellReturn t d ps := by
  let u := fun i => Port.localWord t (ps i)
  let y := (bzero (Fin (2*q)) (Fin q) (Site h)).1
  let z := blank (Fin q) (Site h)
  let σ := (shift_twice u).toPerm (shift u)
  have prep := spread_flat (refOrder q h) y (join_zero rfl rfl) z
  refine (overlap y z _ prep σ (bellPhase d u) (bellUnit d u)).trans ?_
  exact (changeMean _ _ _).trans (bellMean d ps t)

def bellFamily (j : ℕ) (t : ℝ) (f : Driver q h → Fin (2*q))
    (D : Finset (Driver q h)) : Test (Borrowed q h j) :=
  withSpare _ (bellOperator (bellChecks f D) (visits D) t)

theorem bell_empty (j : ℕ) (t : ℝ) (f : Driver q h → Fin (2*q)) :
    bellFamily j t f ∅ = LinearIsometryEquiv.refl ℂ _ := by
  let d := bellChecks f ∅
  let u := fun i => Port.localWord t (visits (∅ : Finset (Driver q h)) i)
  let σ := (shift_twice u).toPerm (shift u)
  have sh (x) : σ x = x := by
    change shift u x = x
    funext i k
    simp [shift,u,visits,Port.localWord,word,Spin.identity]
  have id : kick (Equiv.prodCongr (Equiv.refl _) σ) (bellPhase d u) (bellUnit d u) =
      LinearIsometryEquiv.refl ℂ _ := by
    apply LinearIsometryEquiv.ext; intro v; apply PiLp.ext; rintro ⟨x,y⟩
    change bellPhase d u (x,y) * v (x,σ y) = v (x,y)
    rw [sh]
    simp [bellPhase,d,bellChecks,checkPhase,Graph.dr,Graph.edges,u,visits,
      Port.localWord,word,Spin.identity,Spin.amp]
  have e : bellOperator d (visits (∅ : Finset (Driver q h))) t =
      LinearIsometryEquiv.refl ℂ _ := by
    change sandwich _ (kick (Equiv.prodCongr (Equiv.refl _) σ) (bellPhase d u) (bellUnit d u)) = _
    rw [id]; apply LinearIsometryEquiv.ext; intro v
    exact LinearIsometryEquiv.symm_apply_apply _ _
  unfold bellFamily
  rw [e]
  rfl

end WideOR.Upper
