import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Graph

variable {A B : Type} [DecidableEq A] [DecidableEq B]
abbrev Edges (A B : Type) := Finset (A × B)
abbrev left (E : Edges A B) := E.image Prod.fst
abbrev right (E : Edges A B) := E.image Prod.snd

/-- Every nonempty subgraph with at most g edges has more vertices than
edges. This is the forest criterion for excluding cycles of length ≤ g. -/
def Sparse (E : Edges A B) (g : ℕ) :=
  ∀ F ⊆ E, F.Nonempty → F.card ≤ g → F.card + 1 ≤ (left F).card + (right F).card

variable {E F P Q : Edges A B} {r e : A × B} {g k : ℕ}

theorem Sparse.sub (h : Sparse E g) (s : F ⊆ E) : Sparse F g :=
  fun T t => h T (t.trans s)

/-- A connected witness containing a fixed root edge. -/
def Link (r : A × B) (F : Edges A B) (k : ℕ) (e : A × B) :=
  ∃ P ⊆ F, r ∈ P ∧ e ∈ P ∧ P.card ≤ k ∧ (left P).card + (right P).card ≤ P.card + 1

def Tree (r : A × B) (F : Edges A B) (k : ℕ) :=
  F.card + 1 ≤ (left F).card + (right F).card ∧ ∀ e ∈ F, Link r F k e

theorem Link.mono (h : Link r F k e) (s : F ⊆ E) {m} (le : k ≤ m) : Link r E m e := by
  obtain ⟨P,p,a,b,d,t⟩ := h
  exact ⟨P,p.trans s,a,b,d.trans le,t⟩

theorem Link.next {f : A × B} (h : Link r F k f) (s : F ⊆ E) (he : e ∈ E)
    (touch : e.1 = f.1 ∨ e.2 = f.2) : Link r E (k+1) e := by
  by_cases old : e ∈ F ∧ e = f
  · rw [old.2]; exact h.mono s (Nat.le_succ _)
  obtain ⟨P,p,a,b,d,t⟩ := h
  by_cases inside : e ∈ P
  · exact ⟨P,p.trans s,a,inside,by omega,t⟩
  refine ⟨insert e P, insert_subset he (p.trans s), mem_insert_of_mem a,
    mem_insert_self _ _, (card_insert_le _ _).trans (by omega), ?_⟩
  unfold left right at *
  rw [image_insert,image_insert,card_insert_of_notMem inside]
  rcases touch with u | u
  · rw [u,insert_eq_of_mem (mem_image_of_mem Prod.fst b)]
    have := card_insert_le e.2 (P.image Prod.snd)
    omega
  · rw [u,insert_eq_of_mem (mem_image_of_mem Prod.snd b)]
    have := card_insert_le e.1 (P.image Prod.fst)
    omega

private theorem merge (h : Sparse E g) (p : P ⊆ E) (_q : Q ⊆ E)
    (hp : r ∈ P) (hq : r ∈ Q) (small : P.card ≤ g)
    (a : (left P).card + (right P).card ≤ P.card+1)
    (b : (left Q).card + (right Q).card ≤ Q.card+1) :
    (left (P ∪ Q)).card + (right (P ∪ Q)).card ≤ (P ∪ Q).card+1 := by
  have t := h (P ∩ Q) (inter_subset_left.trans p) ⟨r, mem_inter.mpr ⟨hp,hq⟩⟩
    ((card_le_card inter_subset_left).trans small)
  have l : left (P ∩ Q) ⊆ left P ∩ left Q :=
    subset_inter (image_mono _ inter_subset_left) (image_mono _ inter_subset_right)
  have u : right (P ∩ Q) ⊆ right P ∩ right Q :=
    subset_inter (image_mono _ inter_subset_left) (image_mono _ inter_subset_right)
  have cl := card_le_card l
  have cu := card_le_card u
  have ll := card_union_add_card_inter (left P) (left Q)
  have rr := card_union_add_card_inter (right P) (right Q)
  have pq := card_union_add_card_inter P Q
  simp only [left,right,image_union] at *
  omega

private theorem missing (h : Sparse E g) (sub : F ⊆ E) (tr : Tree r F k)
    (lim : 2*k+1 ≤ g) (he : e ∈ E) (new : e ∉ F) :
    e.1 ∉ left F ∨ e.2 ∉ right F := by
  by_contra! bad
  obtain ⟨i,hi,ei⟩ := mem_image.mp bad.1
  obtain ⟨j,hj,ej⟩ := mem_image.mp bad.2
  obtain ⟨P,p,a,b,d,t⟩ := tr.2 i hi
  obtain ⟨Q,q,x,y,f,w⟩ := tr.2 j hj
  have r1 := merge h (p.trans sub) (q.trans sub) a x (by omega) t w
  have inc := union_subset p q
  have ne : e ∉ P ∪ Q := fun m => new (inc m)
  have small := card_union_le P Q
  have bound := h _ (insert_subset he (inc.trans sub)) (insert_nonempty _ _)
    ((card_insert_le _ _).trans (by omega))
  have l : e.1 ∈ left (P ∪ Q) := mem_image.mpr ⟨i,mem_union_left _ b,ei⟩
  have u : e.2 ∈ right (P ∪ Q) := mem_image.mpr ⟨j,mem_union_right _ y,ej⟩
  simp only [left,right,image_insert,insert_eq_of_mem l,insert_eq_of_mem u,
    card_insert_of_notMem ne] at bound
  unfold left right at r1
  omega

theorem grow (h : Sparse E g) (f : F ⊆ E) (tr : Tree r F k)
    (lim : 2*(k+1)+1 ≤ g) (D : Edges A B) (sub : D ⊆ E)
    (adj : ∀ e ∈ D, ∃ i ∈ F, e.1 = i.1 ∨ e.2 = i.2) :
    Tree r (F ∪ D) (k+1) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact ⟨tr.1,fun e he => (tr.2 e he).mono (Subset.refl _) (Nat.le_succ _)⟩
  | @insert e D fresh ih =>
    have inc := (subset_insert e D).trans sub
    have prev := ih inc (fun i hi => adj i (mem_insert_of_mem hi))
    rw [union_insert]
    by_cases old : e ∈ F ∪ D
    · rwa [insert_eq_of_mem old]
    have he := sub (mem_insert_self _ _)
    obtain ⟨i,hi,rel⟩ := adj e (mem_insert_self _ _)
    constructor
    · have t := prev.1
      rcases missing h (union_subset f inc) prev lim he old with l | u
      · rw [show left (insert e (F ∪ D)) = insert e.1 (left (F ∪ D)) by simp [left],
          card_insert_of_notMem l, card_insert_of_notMem old]
        have m := card_le_card (image_mono (f := Prod.snd) (subset_insert e (F ∪ D)))
        unfold left right at t ⊢
        omega
      · rw [show right (insert e (F ∪ D)) = insert e.2 (right (F ∪ D)) by simp [right],
          card_insert_of_notMem u, card_insert_of_notMem old]
        have m := card_le_card (image_mono (f := Prod.fst) (subset_insert e (F ∪ D)))
        unfold left right at t ⊢
        omega
    · intro a ha
      rcases mem_insert.mp ha with eq | ha
      · subst a
        exact (tr.2 i hi).next (subset_union_left.trans (subset_insert _ _)) (mem_insert_self _ _) rel
      · exact (prev.2 a ha).mono (subset_insert _ _) le_rfl

end WideOR.Upper.Graph
