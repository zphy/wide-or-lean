import WideOR.Upper.Growth

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Graph
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable {E F : Edges A B} {r : A × B} {g k : ℕ}

def dl (E : Edges A B) (a : A) := (E.filter fun e => e.1 = a).card
def dr (E : Edges A B) (b : B) := (E.filter fun e => e.2 = b).card

private theorem step (h : Sparse E g) (sub : F ⊆ E) (tr : Tree r F k)
    (lim : 2*(k+2)+1 ≤ g)
    (dl2 : ∀ a ∈ left E, 2 ≤ dl E a) (dr2 : ∀ b ∈ right E, 2 ≤ dr E b)
    (D : Finset A) (dl3 : ∀ a ∈ left E, a ∉ D → 3 ≤ dl E a) :
    ∃ G ⊆ E, Tree r G (k+2) ∧ (left F).card+2 ≤ (left G).card ∧
      2*(left F).card+2 ≤ (left G).card + D.card := by
  let U := E.filter fun e => e.1 ∈ left F
  have fu : F ⊆ U := fun e he => mem_filter.mpr ⟨sub he,mem_image_of_mem Prod.fst he⟩
  have ue : U ⊆ E := filter_subset _ _
  have tu := grow h sub tr (by omega) U ue (by
    intro e he
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨i,hi,Or.inl eq.symm⟩)
  rw [union_eq_right.mpr fu] at tu
  have lu : left U ⊆ left F := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp he).2
  let G := E.filter fun e => e.2 ∈ right U
  have ug : U ⊆ G := fun e he => mem_filter.mpr ⟨ue he,mem_image_of_mem Prod.snd he⟩
  have ge : G ⊆ E := filter_subset _ _
  have tg := grow h ue tu lim G ge (by
    intro e he
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨i,hi,Or.inr eq.symm⟩)
  rw [union_eq_right.mpr ug] at tg
  have rg : right G ⊆ right U := by
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp he).2
  have sumL : ∑ a ∈ left F, dl E a = U.card := sum_card_fiberwise_eq_card_filter _ _ _
  have sumR : ∑ b ∈ right U, dr E b = G.card := sum_card_fiberwise_eq_card_filter _ _ _
  have lower (S : Finset A) (s : S ⊆ left F) :
      S.card * 2 ≤ ∑ a ∈ S, dl E a := by
    simpa using (sum_le_sum (s := S) (f := fun _ => 2) (g := dl E)
      (fun a ha => dl2 a (image_mono Prod.fst sub (s ha))))
  have n := lower _ (Subset.refl _)
  have m : (right U).card * 2 ≤ G.card := by
    rw [← sumR]
    simpa using (sum_le_sum (s := right U) (f := fun _ => 2) (g := dr E)
      fun b hb => dr2 b (image_mono Prod.snd ue hb))
  have three : (left F \ D).card * 3 ≤ ∑ a ∈ left F \ D, dl E a := by
    simpa using (sum_le_sum (s := left F \ D) (f := fun _ => 3) (g := dl E)
      fun a ha => dl3 a (image_mono Prod.fst sub (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2)
  have two := lower (left F ∩ D) inter_subset_left
  have tot := sum_sdiff (f := dl E) (inter_subset_left : left F ∩ D ⊆ left F)
  rw [sdiff_inter_self_left] at tot
  have split := card_sdiff_add_card_inter (left F) D
  have small : (left F ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have a := tu.1
  have b := tg.1
  have c := card_le_card lu
  have d := card_le_card rg
  exact ⟨G,ge,tg,by omega,by omega⟩

/-- Expand directly in the bipartite subgraph. At most |D| left
vertices can fail to branch. No suppression or multigraph is needed. -/
theorem expansion (h : Sparse E g) (ne : E.Nonempty)
    (dl2 : ∀ a ∈ left E, 2 ≤ dl E a) (dr2 : ∀ b ∈ right E, 2 ≤ dr E b)
    (D : Finset A) (dl3 : ∀ a ∈ left E, a ∉ D → 3 ≤ dl E a)
    (k : ℕ) (lim : 4*k + 3 ≤ g) :
    2^(k-D.card) ≤ (left E).card := by
  obtain ⟨r,hr⟩ := ne
  have claim : ∃ F ⊆ E, Tree r F (2*k+1) ∧ k+1 ≤ (left F).card ∧
      (D.card ≤ k → 2^(k-D.card) + D.card ≤ (left F).card) := by
    induction k with
    | zero =>
      refine ⟨{r},singleton_subset_iff.mpr hr,⟨by simp [left,right],?_⟩,by simp [left],?_⟩
      · intro e he
        rw [mem_singleton.mp he]
        exact ⟨{r},Subset.refl _,by simp,by simp,by simp,by simp [left,right]⟩
      · intro z
        simp [left, show D.card = 0 by omega]
    | succ k ih =>
      obtain ⟨F,f,t,b,c⟩ := ih (by omega)
      obtain ⟨G,q,s,m,n⟩ := step h f t (by omega) dl2 dr2 D dl3
      rw [show 2*k+1+2=2*(k+1)+1 by omega] at s
      refine ⟨G,q,s,by omega,fun le => ?_⟩
      by_cases lt : D.card ≤ k
      · rw [show k+1-D.card=k-D.card+1 by omega,pow_succ]
        have := c lt
        omega
      · rw [show k+1-D.card=0 by omega,pow_zero]; omega
  obtain ⟨F,f,_,b,c⟩ := claim
  have le : (left F).card ≤ (left E).card := card_le_card (image_mono Prod.fst f)
  by_cases d : D.card ≤ k
  · have := c d; omega
  · rw [show k-D.card=0 by omega,pow_zero]; omega

theorem dependency (h : Sparse E g) (ne : E.Nonempty)
    (degree : ∀ a ∈ left E, dl E a = 3) (checks : ∀ b ∈ right E, Even (dr E b))
    (k : ℕ) (lim : 4*k+3 ≤ g) : 2^k ≤ (left E).card := by
  have d2 (b : B) (hb : b ∈ right E) : 2 ≤ dr E b := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    have pos : 0 < dr E e.2 := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    obtain ⟨m,hm⟩ := checks _ (mem_image_of_mem Prod.snd he)
    omega
  simpa using expansion h ne (fun a ha => (show 2 ≤ 3 by decide).trans (degree a ha).ge)
    d2 ∅ (fun a ha _ => (degree a ha).ge) k lim

end WideOR.Upper.Graph
