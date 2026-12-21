import WideOR.Basic
open Finset
noncomputable section
namespace WideOR
open scoped Classical

variable {J : Wires} {S : ℕ → Wires}

theorem touched (sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (A : Wires) :
    (J.filter fun i => ¬ Disjoint A (S i)).card ≤ A.card := by
  let D := J.filter fun i => ¬ Disjoint A (S i)
  have pick : ∀ i ∈ D, ∃ x, x ∈ A ∧ x ∈ S i := by
    intro i hi
    exact not_disjoint_iff.mp (mem_filter.mp hi).2
  choose! f hf using pick
  apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
  intro i hi j hj eq
  by_contra ne
  exact disjoint_left.mp (sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)
    (hf i hi).2 (eq.symm ▸ (hf j hj).2 : f i ∈ S j)

theorem pack (J : Wires) (S R : ℕ → Wires) (k : ℕ)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (incl : ∀ i ∈ J, i ∈ S i ∧ S i ⊆ R i)
    (size : ∀ i ∈ J, (R i).card ≤ k)
    (closed : ∀ i j, Disjoint (R i) (S j) → Disjoint (R i) (R j)) :
    ∃ D ⊆ J, J.card ≤ D.card * k ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (R i) (R j) := by
  by_cases e : J.Nonempty
  · obtain ⟨i, hi⟩ := e
    let K := J.filter fun j => Disjoint (R i) (S j)
    have sub : K ⊆ J := filter_subset _ _
    have no : i ∉ K := by
      intro h
      exact disjoint_left.mp (mem_filter.mp h).2 ((incl i hi).2 (incl i hi).1) (incl i hi).1
    have smaller : K.card < J.card := card_lt_card ⟨sub, fun h => no (h hi)⟩
    obtain ⟨D, hd, num, pairs⟩ := pack K S R k
      (fun a ha b hb => sep a (sub ha) b (sub hb)) (fun a ha => incl a (sub ha))
      (fun a ha => size a (sub ha)) closed
    refine ⟨insert i D, insert_subset hi (hd.trans sub), ?_, ?_⟩
    · rw [card_insert_of_notMem (show i ∉ D from fun h => no (hd h)), add_mul, one_mul]
      have h : K.card + (J.filter fun j => ¬ Disjoint (R i) (S j)).card = J.card :=
        card_filter_add_card_filter_not _
      have loss := (touched sep (R i)).trans (size i hi)
      omega
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl | haD <;> rcases mem_insert.mp hb with rfl | hbD
      · exact False.elim (ne rfl)
      · exact closed _ _ (mem_filter.mp (hd hbD)).2
      · exact (closed _ _ (mem_filter.mp (hd haD)).2).symm
      · exact pairs a haD b hbD ne
  · exact ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp e], by simp⟩
termination_by J.card

end WideOR
