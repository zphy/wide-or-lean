import Mathlib.Data.List.ProdSigma
import WideOR.Upper.Assignment
import WideOR.Upper.Phase
import Mathlib.Data.Fintype.Prod

open Finset Real
open scoped Classical
noncomputable section
namespace WideOR.Upper
open Graph

variable {n b m k : ℕ}

/-- Split the input into at most m consecutive blocks of width b.
The same quotient and remainder label the schedule of the parity graph. -/
def group (hb : 0 < b) (fit : n ≤ m*b) (i : Fin n) : Fin m :=
  ⟨i.val / b,(Nat.div_lt_iff_lt_mul hb).mpr (i.isLt.trans_le fit)⟩

def weight (hb : 0 < b) (fit : n ≤ m*b) (D : Finset (Fin n)) (j : Fin m) :=
  (D.filter fun i => group hb fit i = j).card

theorem weight_bound (hb : 0 < b) (fit : n ≤ m*b) (D : Finset (Fin n)) (j : Fin m) :
    weight hb fit D j ≤ b := by
  let r (i : Fin n) : Fin b := ⟨i.val % b,Nat.mod_lt _ hb⟩
  unfold weight
  apply le_trans _ (show (univ : Finset (Fin b)).card ≤ b by simp)
  apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
  intro i hi l hl e
  have q : i.val / b = l.val / b := congrArg Fin.val
    ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  have t : i.val % b = l.val % b := congrArg Fin.val e
  apply Fin.ext
  exact (Nat.div_add_mod i.val b).symm.trans (by rw [q,t,Nat.div_add_mod])

theorem sum_weight (hb : 0 < b) (fit : n ≤ m*b) (D : Finset (Fin n)) :
    ∑ j, weight hb fit D j = D.card :=
  (card_eq_sum_card_fiberwise (f := group hb fit) (fun _ _ => mem_univ _)).symm

abbrev Slots (n : ℕ) := Fin n × Fin 3
def checks (f : Slots n → Fin (2*m)) (D : Finset (Fin n)) :=
  dr (edges (D ×ˢ (univ : Finset (Fin 3))) Prod.fst f)

/-- Three distinct checks per bit. For every nonempty set of rows,
the return amplitude is small. The slack in the degree cap simplifies
the choice of parameters. -/
theorem blockDesign (hb : 0 < b) (fit : n ≤ m*b)
    (room : (b*3) * (2*(b*3))^(4*k+3) < m) :
    ∃ f : Slots n → Fin (2*m), Function.Injective (fun j => (j.1,f j)) ∧
      ∀ D : Finset (Fin n), D.Nonempty →
        ‖phaseReturn b (checks f D) (weight hb fit D)‖ ≤
          exp (-(π^2 * (↑(2^k : ℕ) : ℝ) / (8 * (b:ℝ)^2))) := by
  let c : Slots n → Fin b × Fin 3 := fun i => (⟨i.1.val % b,Nat.mod_lt _ hb⟩,i.2)
  have inj : Function.Injective (fun i : Slots n => (i.1,c i)) :=
    fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
  have cap (j : Fin b × Fin 3) :
      (univ.filter fun i => c i = j).card ≤ m := by
    apply le_trans _ (show (univ : Finset (Fin m)).card ≤ m by simp)
    apply card_le_card_of_injOn (fun i => group hb fit i.1) (fun _ _ => mem_univ _)
    intro i hi l hl eq
    have e := (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
    have t : i.1.val % b = l.1.val % b := congrArg (fun z => z.1.val) e
    have q : i.1.val / b = l.1.val / b := congrArg Fin.val eq
    exact Prod.ext (Fin.ext ((Nat.div_add_mod i.1.val b).symm.trans
      (by rw [q,t,Nat.div_add_mod]))) (Prod.mk.inj e).2
  have pos : 0 < 2*m := by omega
  let slots := List.finRange n ×ˢ List.finRange 3
  have cover : slots.toFinset = univ := by ext ⟨i,j⟩; simp [slots,List.mem_product]
  let f := greedy (⟨0,pos⟩ : Fin (2*m)) (List.finRange _) (4*k+3)
    (Prod.fst : Slots n → Fin n) c slots.dedup
  obtain ⟨hf,_,sparse⟩ := assign (g := 4*k+3) pos slots univ cover Prod.fst c inj.injOn (by
      intro j; simp only [Fintype.card_prod,Fintype.card_fin]; exact lt_of_le_of_lt (Nat.add_le_add_right (cap j) _) (by omega))
  refine ⟨f,fun _ _ e => hf (mem_univ _) (mem_univ _) e,fun D ne => ?_⟩
  apply phase_bound hb _ _ (weight_bound hb fit D)
  intro even
  rw [sum_weight]
  let J := D ×ˢ (univ : Finset (Fin 3))
  let E := edges J Prod.fst f
  have sub : E ⊆ edges univ Prod.fst f := image_mono _ (subset_univ J)
  have leftD : left E ⊆ D := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_product.mp hi).1
  have degree (a : Fin n) (ha : a ∈ left E) : dl E a = 3 := by
    unfold E J
    rw [left_degree _ _ _ (hf.mono (subset_univ _)), filter_product_left (fun i => i = a)]
    have eq : (D.filter fun i => i = a) = {a} := by ext i; simp only [mem_filter,mem_singleton]; exact ⟨And.right,fun e => ⟨e.symm ▸ leftD ha,e⟩⟩
    rw [eq]; simp
  have en : E.Nonempty := by
    obtain ⟨a,ha⟩ := ne
    exact ⟨(a,f (a,0)),mem_image.mpr ⟨(a,0),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩⟩
  exact (dependency (sparse.sub sub) en degree (fun i _ => even i) k le_rfl).trans
    (card_le_card leftD)

end WideOR.Upper
