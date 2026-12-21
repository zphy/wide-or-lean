import WideOR.Upper.Distance
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Graph

variable {A B : Type} [DecidableEq A] [DecidableEq B] {E : Edges A B} {g d : ℕ}

def near (E : Edges A B) (e : A × B) :=
  (E.filter fun i => i.1 = e.1) ∪ (E.filter fun i => i.2 = e.2)

def ball (E : Edges A B) (a : A) : ℕ → Edges A B
  | 0 => E.filter fun e => e.1 = a
  | n+1 => (ball E a n).biUnion (near E)

theorem ball_sub (E : Edges A B) (a : A) (n : ℕ) : ball E a n ⊆ E := by
  cases n with
  | zero => exact filter_subset _ _
  | succ n =>
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact union_subset (filter_subset _ _) (filter_subset _ _) hi

theorem ball_inc (E : Edges A B) (a : A) (n : ℕ) : ball E a n ⊆ ball E a (n+1) := by
  intro e he
  exact mem_biUnion.mpr ⟨e,he,mem_union_left _ (mem_filter.mpr ⟨ball_sub E a n he,rfl⟩)⟩

theorem ball_card (h : ∀ a, dl E a ≤ d) (t : ∀ b, dr E b ≤ d)
    (a : A) (n : ℕ) : (ball E a n).card ≤ d * (2*d)^n := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact h a
  | succ n ih =>
    rw [ball, pow_succ, ← mul_assoc]
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    have b (i : A × B) : (near E i).card ≤ 2*d := by
      rw [show 2*d = d+d by omega]
      exact (card_union_le _ _).trans (Nat.add_le_add (h _) (t _))
    simpa using sum_le_card_nsmul (ball E a n) (fun i => (near E i).card) (2*d) (fun i _ => b i)

private theorem connected {S : Edges A B} {a : A}
    (h : Sparse E g) (sub : S ⊆ E) (sz : S.card ≤ g)
    (tight : (left S).card + (right S).card ≤ S.card+1)
    (ha : a ∈ left S) : S ⊆ ball E a g := by
  have claim (n : ℕ) : S ⊆ ball E a n ∨ n < (S ∩ ball E a n).card := by
    induction n with
    | zero =>
      obtain ⟨i,hi,eq⟩ := mem_image.mp ha
      exact Or.inr (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨sub hi,eq⟩⟩⟩)
    | succ n ih =>
      let L := S ∩ ball E a n
      let R := S \ L
      rcases ih with done | prev
      · exact Or.inl (done.trans (ball_inc _ _ _))
      by_cases done : S ⊆ ball E a (n+1)
      · exact Or.inl done
      right
      have ls : L ⊆ S := inter_subset_left
      have rs : R ⊆ S := sdiff_subset
      have rn : R.Nonempty := sdiff_nonempty.mpr (fun q => done
        ((q.trans inter_subset_right).trans (ball_inc E a n)))
      have cl := h L (ls.trans sub) (card_pos.mp (Nat.zero_lt_of_lt prev))
        ((card_le_card ls).trans sz)
      have cr := h R (rs.trans sub) rn ((card_le_card rs).trans sz)
      have more : L ⊂ S ∩ ball E a (n+1) := by
        refine ⟨inter_subset_inter (Subset.refl _) (ball_inc _ _ _), fun same => ?_⟩
        have no (i : A × B) (hi : i ∈ L) (j : A × B) (hj : j ∈ R)
            (meet : j.1 = i.1 ∨ j.2 = i.2) : False := by
          apply (mem_sdiff.mp hj).2
          apply same
          refine mem_inter.mpr ⟨rs hj,mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,?_⟩⟩
          rcases meet with eq | eq
          · exact mem_union_left _ (mem_filter.mpr ⟨sub (rs hj),eq⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨sub (rs hj),eq⟩)
        have dl : Disjoint (left L) (left R) := by
          apply disjoint_left.mpr
          intro a ha hb
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
          obtain ⟨j,hj,eq⟩ := mem_image.mp hb
          exact no i hi j hj (.inl eq)
        have dr : Disjoint (right L) (right R) := by
          apply disjoint_left.mpr
          intro a ha hb
          obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
          obtain ⟨j,hj,eq⟩ := mem_image.mp hb
          exact no i hi j hj (.inr eq)
        have split : L ∪ R = S := union_sdiff_of_subset ls
        have card : L.card + R.card = S.card := (card_union_of_disjoint disjoint_sdiff).symm.trans
          (congrArg Finset.card split)
        have l : (left L).card + (left R).card = (left S).card := by
          rw [← card_union_of_disjoint dl, left,left,← image_union,split]
        have r : (right L).card + (right R).card = (right S).card := by
          rw [← card_union_of_disjoint dr, right,right,← image_union,split]
        omega
      exact lt_of_le_of_lt prev (card_lt_card more)
  exact (claim g).resolve_right (not_lt.mpr ((card_le_card inter_subset_left).trans sz))

theorem add_edge (h : Sparse E g) (a : A) (b : B) (far : b ∉ right (ball E a g)) :
    Sparse (insert (a,b) E) g := by
  intro T inc ne size
  by_cases contains : (a,b) ∈ T
  · let S := T.erase (a,b)
    have sub : S ⊆ E := by
      intro e he
      exact (mem_insert.mp (inc (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
    have eq : T = insert (a,b) S := (insert_erase contains).symm
    have diff : S.card + 1 = T.card := card_erase_add_one contains
    by_cases non : S.Nonempty
    · have cnt := h S sub non (by omega)
      have la : left T = insert a (left S) := by rw [eq]; simp [left]
      have rb : right T = insert b (right S) := by rw [eq]; simp [right]
      rw [la,rb]
      have u := card_le_card (subset_insert a (left S))
      have v := card_le_card (subset_insert b (right S))
      by_contra! bad
      have al : a ∈ left S := by
        by_contra miss
        rw [card_insert_of_notMem miss] at bad
        omega
      have br : b ∈ right S := by
        by_contra miss
        rw [card_insert_of_notMem miss] at bad
        omega
      exact far (image_mono Prod.snd (connected h sub (by omega) (by omega) al) br)
    · rw [eq, not_nonempty_iff_eq_empty.mp non]; simp [left,right]
  · exact h T (fun e he => (mem_insert.mp (inc he)).resolve_left
      (fun a' => contains (a' ▸ he))) ne size

end WideOR.Upper.Graph
