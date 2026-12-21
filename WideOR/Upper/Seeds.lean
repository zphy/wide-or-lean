import WideOR.Upper.Recursive
import WideOR.Upper.Substitute

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

abbrev SeedBits (m : ℕ) := Fin (2*m) ⊕ Fin m

def seedOrder (m : ℕ) :
    PhaseSeed (Fin (2*m)) (Fin m) ≃ (SeedBits m → Bool) :=
  (Equiv.prodPUnit _).trans (joinBits (Equiv.refl _) (Equiv.refl _))

theorem order_zero (m : ℕ) : seedOrder m (pzero _ _) = fun _ => false :=
  join_zero rfl rfl

variable {s n : ℕ}

def countBits (s n : ℕ) := 3 * blocks s n

def probeLabel (s n : ℕ) : Seed s n ≃ Probes (countBits s n) :=
  let order : SeedBits (blocks s n) ≃ Fin (countBits s n) :=
    Fintype.equivFinOfCardEq (by simp [SeedBits,countBits]; omega)
  (seedOrder _).trans (order.arrowCongr (Equiv.refl _))

theorem probeLabel_zero (s n : ℕ) :
    probeLabel s n (origin s n) = emptyProbes (countBits s n) := by
  unfold probeLabel origin
  rw [Equiv.trans_apply,order_zero]; rfl

def seedTree (s n : ℕ) := tree s (countBits s n)

def seedCall (s n : ℕ) := branches (fun d => (seedTree s n).gate (probeLabel s n d))

theorem seedCall_exact (s n : ℕ) :
    Accurate (seedCall s n) (origin s n) (seedTree s n).zero 0 := by
  apply from_columns
  intro d a
  rw [Node.column,← probeLabel_zero]
  unfold answer
  by_cases eq : d = origin s n <;> simp [eq]

theorem seedCall_inv (s n : ℕ) : Function.Involutive (seedCall s n) :=
  branch_inv _ (fun d => (seedTree s n).twice (probeLabel s n d))

abbrev Scratch (s n : ℕ) := (seedTree s n).aux × Seed s n
def zeros (s n : ℕ) : Scratch s n := ((seedTree s n).zero,origin s n)

variable {D : Type} [Fintype D]

def completed (s n : ℕ) (W : D → Test (Seed s n)) := usingSeed W (seedCall s n)

theorem completed_good {W : D → Test (Seed s n)} {z : D} {ε : ℝ}
    (good : Clean W z (origin s n) ε) :
    Accurate (completed s n W) z (zeros s n) ε := substitute good (seedCall_exact s n)

theorem completed_inv (s n : ℕ) (W : D → Test (Seed s n)) :
    Function.Involutive (completed s n W) := usingSeed_inv _ _ (seedCall_inv s n)

end WideOR.Upper
