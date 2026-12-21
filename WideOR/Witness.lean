import WideOR.Basic
import Mathlib.Tactic.Abel
open Finset
noncomputable section
namespace WideOR
open scoped Classical

/-- One choice hits at least a 1/r fraction of the remaining histories. -/
private theorem hit {H Y : Type} {s : Finset H} {t : Finset Y} {r : ℕ}
    (p : Y → H → Prop) (hs : s.Nonempty) (ht : t.card ≤ r)
    (cover : ∀ h ∈ s, ∃ y ∈ t, p y h) :
    ∃ y ∈ t, s.card ≤ r * (s.filter (p y)).card := by
  obtain ⟨h, hh⟩ := hs
  obtain ⟨a, ha, _⟩ := cover h hh
  obtain ⟨y, hy, hmax⟩ := exists_max_image t (fun y => (s.filter (p y)).card) ⟨a, ha⟩
  refine ⟨y, hy, ?_⟩
  calc
    s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ s, ∑ b ∈ t, if p b i then 1 else 0 := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole, Nat.cast_id]
      obtain ⟨b, hb, hp⟩ := cover i hi
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hp⟩⟩
    _ = ∑ b ∈ t, (s.filter (p b)).card := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
    _ ≤ t.card * (s.filter (p y)).card := sum_le_card_nsmul _ _ _ hmax
    _ ≤ _ := Nat.mul_le_mul_right _ ht

private theorem shrink {n a k r : ℕ} (hr : 0 < r) (hk : n ≤ r * a)
    (h : (n : ℝ) < Real.exp (((k : ℝ) + 1) / r)) :
    (n : ℝ) - a < Real.exp ((k : ℝ) / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : (n : ℝ) ≤ r * (a : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (n : ℝ) * (-(1 / (r : ℝ)) + 1) := by
      have e := (div_le_iff₀ hr').mpr (show (n : ℝ) ≤ a * (r : ℝ) by rwa [mul_comm])
      rw [mul_add, mul_neg, ← mul_div_assoc, mul_one]
      linarith
    _ ≤ (n : ℝ) * Real.exp (-(1 / (r : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ < Real.exp (((k : ℝ) + 1) / r) * Real.exp (-(1 / (r : ℝ))) :=
      mul_lt_mul_of_pos_right h (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add, add_div]; ring_nf

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {I J : Wires} {B r q : ℕ} {M : Op V} {ε : ℝ} {z : V}

private theorem separateAux {J : Wires} {M : Op V} {ε : ℝ} {z : V} (b : Data L I) (c : Cut L b.X M J B r q)
    (sub : J ⊆ I) (hr : 0 < r) (small : (c.hs.card : ℝ) < Real.exp ((J.card : ℝ) / r))
    (hz : ‖z‖ = 1) (ap : Approx b J M z ε) :
    1 ≤ 2 ^ J.card * ε := by
  by_cases ne : c.hs.Nonempty
  · have jp : 0 < J.card := by
      by_contra! h
      rw [show J.card = 0 by omega, Nat.cast_zero, zero_div, Real.exp_zero] at small
      exact (not_lt.mpr (show (1 : ℝ) ≤ c.hs.card by exact_mod_cast card_pos.mpr ne)) small
    obtain ⟨i, hi⟩ := card_pos.mp jp
    obtain ⟨Y, hY, hloc, cover⟩ := c.options i hi
    let p := fun y h => c.term h * b.X i = y * c.term h
    obtain ⟨y, hy, hh⟩ := hit p ne hY cover
    let s := c.hs.filter (fun h => ¬p y h)
    have ss : s ⊆ c.hs := filter_subset _ _
    let d := fun A : Op V => A * b.X i - y * A
    have total : ∑ h ∈ s, d (c.term h) = d M := by
      calc
        _ = ∑ h ∈ c.hs, d (c.term h) := by
          apply sum_subset ss
          intro h hm hn
          have hp : p y h := by by_contra h'; exact hn (mem_filter.mpr ⟨hm, h'⟩)
          exact sub_eq_zero.mpr hp
        _ = _ := by simp only [d, sum_sub_distrib, ← sum_mul, ← mul_sum, c.total]
    have rest : J.erase i ⊆ J := erase_subset _ _
    let c' : Cut L b.X (d M) (J.erase i) B r q := {
      S := c.S
      size := fun j hj => c.size j (rest hj)
      orig := fun j hj => c.orig j (rest hj)
      sep := fun j hj k hk => c.sep j (rest hj) k (rest hk)
      H := c.H
      hs := s
      count := (card_le_card ss).trans c.count
      term := fun h => d (c.term h)
      total := total
      options := by
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        obtain ⟨Z, hZ, hl, hc⟩ := c.options j hj'
        refine ⟨Z, hZ, hl, fun h hm => ?_⟩
        obtain ⟨w, hw, eq⟩ := hc h (ss hm)
        refine ⟨w, hw, ?_⟩
        have comm := L.commute (c.sep i hi j hj' hne.symm) (hloc y hy).1 (hl w hw).1
        have xx := L.commute (show Disjoint ({i} : Wires) {j} by simp [Ne.symm hne])
          (b.flip i (sub hi)).1 (b.flip j (sub hj')).1
        dsimp [d]
        rw [sub_mul, mul_sub, mul_assoc, xx, ← mul_assoc, eq, mul_assoc y, eq,
          ← mul_assoc y, comm, mul_assoc, mul_assoc] }
    have dec : (c'.hs.card : ℝ) < Real.exp (((J.erase i).card : ℝ) / r) := by
      have card : (J.erase i).card + 1 = J.card := card_erase_add_one hi
      rw [← card, Nat.cast_add, Nat.cast_one] at small
      have e : (c.hs.filter (p y)).card + s.card = c.hs.card :=
        card_filter_add_card_filter_not (p y)
      have e' : ((c.hs.filter (p y)).card : ℝ) + s.card = c.hs.card := by exact_mod_cast e
      change (s.card : ℝ) < _
      linarith [shrink hr hh small]
    have ap' : Approx b (J.erase i) (d M) (-(y z)) (2 * ε) := by
      intro x hx
      have no : i ∉ x := fun h => notMem_erase i J (hx h)
      have a := ap (insert i x) (insert_subset hi (hx.trans rest))
      simp only [insert_ne_empty, if_false, sub_zero] at a
      have e := ap x (hx.trans rest)
      have f : (if x = ∅ then -(y z) else 0) = -y (if x = ∅ then z else 0) := by
        split <;> simp
      rw [f]
      dsimp [d]
      rw [b.step i (sub hi) x ((hx.trans rest).trans sub) no]
      have alg (a b c : V) : a - b - -c = a - (b - c) := by abel
      rw [alg, ← map_sub]
      exact (norm_sub_le _ _).trans (by rw [(hloc y hy).2]; linarith)
    have ih := separateAux b c' (rest.trans sub) hr dec (by rw [norm_neg, (hloc y hy).2, hz]) ap'
    rw [← card_erase_add_one hi, pow_succ, mul_assoc]
    exact ih
  · have h := ap ∅ (empty_subset _)
    have m : M = 0 := by rw [← c.total, not_nonempty_iff_eq_empty.mp ne, sum_empty]
    simp [m, hz] at h
    exact h.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
termination_by J.card
decreasing_by exact card_erase_lt_of_mem hi

theorem separate (b : Data L I) (c : Cut L b.X M J B r q)
    (sub : J ⊆ I) (hr : 0 < r) (charge : q * r < J.card)
    (hz : ‖z‖ = 1) (ap : Approx b J M z ε) : 1 ≤ 2 ^ J.card * ε := by
  apply separateAux b c sub hr _ hz ap
  have lt : (q : ℝ) < J.card / (r : ℝ) :=
    (lt_div_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).mpr (by exact_mod_cast charge)
  calc
    _ ≤ (2 : ℝ) ^ q := by exact_mod_cast c.count
    _ ≤ Real.exp 1 ^ q := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = Real.exp q := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := Real.exp_lt_exp.mpr lt

end WideOR
