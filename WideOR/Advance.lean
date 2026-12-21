import WideOR.Layer
import WideOR.Packing
open Finset
noncomputable section
namespace WideOR
open scoped Classical
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {G J : Wires} {M N : Op V} {T U B r q : ℕ} {w : ℕ → ℕ} {X : ℕ → Op V}

def width (B T : ℕ) := B + B * T

/-- Move the flip through the local factor only. No inverse of the history
or the background is needed. -/
theorem advance (c : Cut L X M J B r q) (p : Plan L G N w T U)
    (few : 2 * p.bad.card ≤ J.card) :
    ∃ D ⊆ J, J.card ≤ D.card * (2 * width B T) ∧
      Nonempty (Cut L X (N * M) D (width B T) (r * 2 ^ B) (q + p.q)) := by
  let K := J.filter fun i => Disjoint p.bad (c.S i)
  have sub : K ⊆ J := filter_subset _ _
  have large : J.card ≤ 2 * K.card := by
    have e : K.card + (J.filter fun i => ¬Disjoint p.bad (c.S i)).card = J.card :=
      card_filter_add_card_filter_not _
    have := touched c.sep p.bad
    omega
  let R := fun i => c.S i ∪ p.reach (c.S i)
  have bound : ∀ i ∈ K, (R i).card ≤ width B T := by
    intro i hi
    have b := c.size i (sub hi)
    exact (card_union_le _ _).trans (Nat.add_le_add b ((p.growth _).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans b))))
  obtain ⟨D, hd, num, sep⟩ := pack K c.S R (width B T)
    (fun i hi j hj => c.sep i (sub hi) j (sub hj))
    (fun i hi => ⟨c.orig i (sub hi), subset_union_left⟩) bound
    (fun i j => p.closed (c.S i) (c.S j))
  have dj := hd.trans sub
  refine ⟨D, dj, large.trans ?_, ⟨{
    S := R
    size := fun i hi => bound i (hd hi)
    orig := fun i hi => mem_union_left _ (c.orig i (dj hi))
    sep := sep
    H := p.H × c.H
    hs := p.hs ×ˢ c.hs
    count := by rw [card_product, add_comm, pow_add]; exact Nat.mul_le_mul p.count c.count
    term := fun h => p.term h.1 * c.term h.2
    total := by rw [sum_product]; simp only [← mul_sum, ← sum_mul, p.total, c.total]
    options := ?_ }⟩⟩
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ num
  intro i hi
  obtain ⟨A, ca, la, ea⟩ := c.options i (dj hi)
  obtain ⟨Z, cz, ez⟩ := p.factors (c.S i) (mem_filter.mp (hd hi)).2.symm
  let f := fun t : Op V × GateOp L (p.reach (c.S i)) => t.2.f * t.1 * t.2.g
  refine ⟨(A ×ˢ Z).image f, card_image_le.trans ?_, ?_, ?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul ca (cz.trans (Nat.pow_le_pow_right (by decide)
      ((card_le_card inter_subset_left).trans (c.size i (dj hi)))))
  · intro y hy
    obtain ⟨⟨a,u⟩, hm, rfl⟩ := mem_image.mp hy
    have loc := la a (mem_product.mp hm).1
    refine ⟨L.mul (L.mul (L.mono subset_union_right u.forward.1)
      (L.mono subset_union_left loc.1)) (L.mono subset_union_right u.backward.1), ?_⟩
    intro x
    exact (u.forward.2 _).trans ((loc.2 _).trans (u.backward.2 x))
  · intro h hh
    obtain ⟨u, hu, b, lb, e⟩ := ez h.1 (mem_product.mp hh).1
    obtain ⟨a, ha, f'⟩ := ea h.2 (mem_product.mp hh).2
    refine ⟨f (a,u), mem_image.mpr ⟨(a,u), mem_product.mpr ⟨ha,hu⟩, rfl⟩, ?_⟩
    have comm := L.commute disjoint_sdiff (la a ha).1 lb
    change p.term h.1 * c.term h.2 * X i = u.f * a * u.g * (p.term h.1 * c.term h.2)
    rw [mul_assoc, f', e, ← mul_assoc _ (u.f * b) (c.term h.2), mul_assoc (u.f * a),
      ← mul_assoc u.g, u.gf, one_mul, mul_assoc u.f a, comm]
    simp only [mul_assoc]

end WideOR
