import WideOR.Upper
import WideOR.Upper.Assembly

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

variable {X Y A B : Type}

/-- Positions, with no permutation of the exponentially many basis labels. -/
def joinBits (a : X ≃ (A → Bool)) (b : Y ≃ (B → Bool)) :
    (X × Y) ≃ (A ⊕ B → Bool) :=
  (a.prodCongr b).trans (Equiv.sumArrowEquivProdArrow A B Bool).symm

theorem join_zero {a : X ≃ (A → Bool)} {b : Y ≃ (B → Bool)} {x : X} {y : Y}
    (p : a x = fun _ => false) (q : b y = fun _ => false) :
    joinBits a b (x,y) = fun _ => false := by
  funext i; cases i <;> simp [joinBits,p,q]

def ones {n : ℕ} : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := univ.filter fun i => x i
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

def label {n : ℕ} [Fintype A] (p : Fintype.card A = n) (b : X ≃ (A → Bool)) :
    X ≃ Finset (Fin n) :=
  b.trans (((Fintype.equivFinOfCardEq p).arrowCongr (Equiv.refl Bool)).trans ones)

theorem label_zero {n : ℕ} [Fintype A] (p : Fintype.card A = n) (b : X ≃ (A → Bool))
    {x : X} (h : b x = fun _ => false) : label p b x = ∅ := by
  ext i; simp [label,ones,h]

abbrev Borrowed (q h j : ℕ) :=
  (Fin j → Bool) × BellSeed (Fin (2*q)) (Fin q) (Site h)

def idle (q h j : ℕ) : Borrowed q h j :=
  (fun _ => false,bzero (Fin (2*q)) (Fin q) (Site h))

abbrev Locations (q h j : ℕ) :=
  Fin j ⊕ (Fin (2*q) ⊕ Fin q × Site h) ⊕ Fin q × Site h

def unpack (q h j : ℕ) : Borrowed q h j ≃ (Locations q h j → Bool) :=
  let reg := (Equiv.curry (Fin q) (Site h) Bool).symm
  joinBits (Equiv.refl _) (joinBits (joinBits (Equiv.refl _) reg) reg)

theorem idle_zero (q h j : ℕ) : unpack q h j (idle q h j) = fun _ => false :=
  join_zero rfl (join_zero (join_zero rfl rfl) rfl)

theorem wires_count (h n : ℕ) :
    Fintype.card (Locations (n / stride h) h (n % stride h)) = remainder h n := by
  rw [remainder_eq]
  simp [Locations,Site]
  ring

theorem reindex_clean [Fintype X] [Fintype Y] [Fintype A] {W : Y → Test A}
    {zero : Y} {o : A} {ε : ℝ} (e : X ≃ Y) (z : X) (hz : e z = zero)
    (good : Clean W zero o ε) : Clean (fun x => W (e x)) z o ε := by
  subst zero
  intro v hv
  let w := fun y => v (e.symm y)
  have unit : ∑ y, ∑ a, ‖w y a‖^2 = 1 := (e.symm.sum_comp
    (fun x => ∑ a, ‖v x a‖^2)).trans hv
  have h := good w unit
  rw [← e.sum_comp] at h
  simpa only [w,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] using h

abbrev Seed (s n : ℕ) := PhaseSeed (Fin (2*blocks s n)) (Fin (blocks s n))
def origin (s n : ℕ) : Seed s n := pzero _ _

def BlockWitness {s n : ℕ} (W : Finset (Fin n) → Test (Seed s n)) :=
  ∃ hb : 0 < width s n, ∃ fit : n ≤ blocks s n * width s n,
    ∃ f : Slots n → Fin (2*blocks s n), Function.Injective (fun j => (j.1,f j)) ∧
    W ∅ = LinearIsometryEquiv.refl ℂ _ ∧
      ∀ D, D.Nonempty → ret (W D) (origin s n) =
        phaseReturn (width s n) (checks f D) (weight hb fit D)

theorem extractBlock {s n : ℕ} (t : BlockAt s n) :
    ∃ W : Finset (Fin n) → Test (Seed s n), BlockWitness (s := s) W ∧
      Clean W ∅ (origin s n) (blockError s n) := by
  obtain ⟨p,l,f,i,W,e,h,g⟩ := t
  exact ⟨W,⟨p,l,f,i,e,h⟩,g⟩

end WideOR.Upper
