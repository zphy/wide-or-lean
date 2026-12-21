import WideOR.Upper.Greedy
import Mathlib.Data.Fintype.Card

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Graph

variable {A B C J : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq J]
  [Fintype B] [Fintype C] {g : ℕ}

/-- Source and matching index are fixed before the assignment. -/
def edges (D : Finset J) (a : J → A) (b : J → B) := D.image fun j => (a j,b j)

omit [DecidableEq J] [Fintype B] in
theorem left_degree (D : Finset J) (a : J → A) (b : J → B)
    (inj : Set.InjOn (fun j => (a j,b j)) D) (i : A) :
    dl (edges D a b) i = (D.filter fun j => a j = i).card := by
  unfold dl edges
  rw [filter_image]
  exact card_image_of_injOn (inj.mono (filter_subset _ _))

omit [DecidableEq J] [Fintype B] in
theorem right_degree (D : Finset J) (a : J → A) (b : J → B)
    (inj : Set.InjOn (fun j => (a j,b j)) D) (i : B) :
    dr (edges D a b) i = (D.filter fun j => b j = i).card := by
  unfold dr edges
  rw [filter_image]
  exact card_image_of_injOn (inj.mono (filter_subset _ _))

omit [DecidableEq C] [DecidableEq J] in
private theorem bound {D : Finset J} {a : J → A} {c : J → C}
    (inj : Set.InjOn (fun j => (a j,c j)) D) (i : A) :
    (D.filter fun j => a j = i).card ≤ Fintype.card C := by
  rw [← card_univ]
  apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
  intro j hj k hk eq
  exact inj (mem_filter.mp hj).1 (mem_filter.mp hk).1
    (Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) eq)

omit [Fintype B] in
private theorem extend {D : Finset J} {a : J → A} {b : J → B}
    (inj : Set.InjOn (fun j => (a j,b j)) D) {i : J} (fresh : i ∉ D)
    {y : B} (h : y ∉ (D.filter fun j => a j = a i).image b) :
    Set.InjOn (fun j => (a j,Function.update b i y j)) (insert i D : Finset J) := by
  have no (j : J) (hj : j ∈ D) : j ≠ i := fun e => fresh (e ▸ hj)
  intro j hj k hk eq
  have eq1 : a j = a k := congrArg Prod.fst eq
  have eq2 : Function.update b i y j = Function.update b i y k := congrArg Prod.snd eq
  rcases mem_insert.mp hj with rfl | jm <;> rcases mem_insert.mp hk with rfl | km
  · rfl
  · rw [Function.update_self, Function.update_of_ne (no _ km)] at eq2
    exact False.elim (h (mem_image.mpr ⟨_,mem_filter.mpr ⟨km,eq1.symm⟩,eq2.symm⟩))
  · rw [Function.update_self, Function.update_of_ne (no _ jm)] at eq2
    exact False.elim (h (mem_image.mpr ⟨_,mem_filter.mpr ⟨jm,eq1⟩,eq2⟩))
  · rw [Function.update_of_ne (no _ jm),Function.update_of_ne (no _ km)] at eq2
    exact inj jm km (Prod.ext eq1 eq2)

def pick (fallback : B) (bad : Finset B) : List B → B
  | [] => fallback
  | y::ys => if y ∈ bad then pick fallback bad ys else y

omit [Fintype B] in
theorem pick_free (fallback : B) (bad : Finset B) (ys : List B)
    (ok : ∃ y ∈ ys, y ∉ bad) : pick fallback bad ys ∉ bad := by
  induction ys with
  | nil => simp at ok
  | cons i l ih =>
    rw [pick]; split
    · next h =>
      apply ih
      obtain ⟨y,hy,no⟩ := ok
      exact ⟨y,(List.mem_cons.mp hy).resolve_left (fun e => no (e.symm ▸ h)),no⟩
    · assumption

/-- Scan a fixed candidate list for the first available target.
The default is never used on a requested edge under the slack condition. -/
def greedy (fallback : B) (pool : List B) (g : ℕ) (a : J → A) (color : J → C) :
    List J → J → B
  | [] => fun _ => fallback
  | i::l =>
    let D := l.toFinset
    let b := greedy fallback pool g a color l
    let used := (D.filter fun j => color j = color i).image b
    let far := right (ball (edges D a b) (a i) g)
    Function.update b i (pick fallback (used ∪ far) pool)

/-- Greedy endpoint selection. Within one color all targets are distinct.
This directly produces a matching schedule, without a subsequent coloring. -/
theorem greedy_ok (fallback : B) (pool : List B) (full : ∀ y, y ∈ pool)
    (l : List J) (nd : l.Nodup) (a : J → A) (color : J → C)
    (src : Set.InjOn (fun j => (a j,color j)) l.toFinset)
    (space : ∀ c, (l.toFinset.filter fun j => color j = c).card +
      Fintype.card C * (2 * Fintype.card C)^g < Fintype.card B) :
    let b := greedy fallback pool g a color l
    Set.InjOn (fun j => (a j,b j)) l.toFinset ∧
      Set.InjOn (fun j => (color j,b j)) l.toFinset ∧ Sparse (edges l.toFinset a b) g := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil]
    refine ⟨by simp,by simp,?_⟩
    intro F s ne _
    have := card_le_card s
    simp [edges] at this
    exact False.elim (ne.ne_empty this)
  | cons i l ih =>
    let D := l.toFinset
    let b := greedy fallback pool g a color l
    have fresh : i ∉ D := by simpa [D] using (List.nodup_cons.mp nd).1
    simp only [List.toFinset_cons] at src space ⊢
    have sub := subset_insert i D
    obtain ⟨inj,matchB,sparse⟩ := ih (List.nodup_cons.mp nd).2 (src.mono sub) (fun c =>
      lt_of_le_of_lt (Nat.add_le_add_right (card_le_card (filter_subset_filter _ sub)) _) (space c))
    let E := edges D a b
    let used := (D.filter fun j => color j = color i).image b
    let far := right (ball E (a i) g)
    have capL (x : A) : dl E x ≤ Fintype.card C := by
      unfold E; rw [left_degree _ _ _ inj]; exact bound (src.mono sub) x
    have swap : Set.InjOn (fun j => (b j,color j)) D := by
      intro j hj k hk eq
      exact matchB hj hk (congrArg Prod.swap eq)
    have capR (x : B) : dr E x ≤ Fintype.card C := by
      unfold E; rw [right_degree _ _ _ inj]; exact bound swap x
    have room : (used ∪ far).card < (univ : Finset B).card := by
      rw [card_univ]
      exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (card_le_card (filter_subset_filter _ sub)))
        (card_image_le.trans (ball_card capL capR _ _)))) (space (color i))
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card room
    let y := pick fallback (used ∪ far) pool
    have free : y ∉ used ∪ far := pick_free _ _ _ ⟨v,full v,hv⟩
    have notUsed : y ∉ used := fun mem => free (mem_union_left _ mem)
    have outside : y ∉ far := fun mem => free (mem_union_right _ mem)
    have new : y ∉ (D.filter fun j => a j = a i).image b := by
      intro bad
      obtain ⟨j,hj,hy⟩ := mem_image.mp bad
      have at0 : (a j,b j) ∈ ball E (a i) 0 := mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      have atg (n : ℕ) : (a j,b j) ∈ ball E (a i) n := by
        induction n with
        | zero => exact at0
        | succ n ind => exact ball_inc E _ _ ind
      apply outside
      rw [← hy]
      exact mem_image_of_mem Prod.snd (atg g)
    refine ⟨extend inj fresh new,extend matchB fresh notUsed,?_⟩
    change Sparse (edges (insert i D) a (Function.update b i y)) g
    have old : edges D a (Function.update b i y) = E := by
      apply image_congr
      intro j hj
      simp only [Function.update_of_ne (show j ≠ i from fun e => fresh (e ▸ hj))]
    unfold edges at old ⊢
    rw [image_insert, old, Function.update_self]
    exact add_edge sparse _ _ outside

theorem assign {k : ℕ} (pos : 0 < k) (l : List J) (D : Finset J) (cover : l.toFinset = D)
    (a : J → A) (color : J → C)
    (src : Set.InjOn (fun j => (a j,color j)) D)
    (space : ∀ c, (D.filter fun j => color j = c).card +
      Fintype.card C * (2 * Fintype.card C)^g < k) :
    let b := greedy (⟨0,pos⟩ : Fin k) (List.finRange k) g a color l.dedup
    Set.InjOn (fun j => (a j,b j)) D ∧
      Set.InjOn (fun j => (color j,b j)) D ∧ Sparse (edges D a b) g := by
  have eq : l.dedup.toFinset = D := by ext x; rw [← cover]; simp
  rw [← eq] at src space ⊢
  apply greedy_ok _ _ (by simp) _ (List.nodup_dedup l) _ _ src
  simpa using space

end WideOR.Upper.Graph
