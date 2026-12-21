import WideOR.Basic
open Finset
noncomputable section
namespace WideOR
open scoped Classical
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {G K : Wires} {M N : Op V} {T U : ℕ} {w v : ℕ → ℕ}

def GateOp.id (L : Net V) (S : Wires) : GateOp L S :=
  ⟨1, 1, ⟨L.one S, fun _ => rfl⟩, ⟨L.one S, fun _ => rfl⟩, one_mul _, one_mul _⟩

def GateOp.join (a : GateOp L G) (b : GateOp L K) : GateOp L (G ∪ K) where
  f := a.f * b.f
  g := b.g * a.g
  forward := ⟨L.mul (L.mono subset_union_left a.forward.1) (L.mono subset_union_right b.forward.1),
    fun x => (a.forward.2 _).trans (b.forward.2 x)⟩
  backward := ⟨L.mul (L.mono subset_union_right b.backward.1) (L.mono subset_union_left a.backward.1),
    fun x => (b.backward.2 _).trans (a.backward.2 x)⟩
  fg := by rw [mul_assoc, ← mul_assoc b.f, b.fg, one_mul, a.fg]
  gf := by rw [mul_assoc, ← mul_assoc a.g, a.gf, one_mul, b.gf]

/-- Arity mass at or above the given cutoff. -/
def mass (G : Wires) (t : ℕ) := if t ≤ G.card then G.card else 0

/-- A branch of a controlled product separates across each cut avoiding its control. -/
def Split (L : Net V) (G : Wires) (c : ℕ) (A : Op V) :=
  ∀ S : Wires, c ∉ S → ∃ a : GateOp L (S ∩ G), ∃ b : Op V, L.onW (G \ S) b ∧ A = a.f * b

/-- One layer. The two branches may have arbitrary control factors. -/
inductive Layer (L : Net V) : Wires → Op V → (ℕ → ℕ) → Prop
  | small {G : Wires} (a : GateOp L G) (size : G.card ≤ 2) : Layer L G a.f (mass G)
  | controlled {G : Wires} (a : GateOp L G) (c : ℕ) (hc : c ∈ G)
      (F : Bool → Op V) (sum : F false + F true = a.f)
      (split : ∀ j, Split L G c (F j)) : Layer L G a.f (mass G)
  | parallel {G K : Wires} {M N : Op V} {w v : ℕ → ℕ} (left : Layer L G M w) (right : Layer L K N v)
      (disj : Disjoint G K) : Layer L (G ∪ K) (M * N) (fun t => w t + v t)

/-- Composable facts about a layer after choosing the two cutoffs.
Only the part of a block inside the layer is counted in reach. -/
structure Plan (L : Net V) (G : Wires) (M : Op V) (w : ℕ → ℕ) (T U : ℕ) where
  bad : Wires
  q : ℕ
  loss : bad.card + w U ≤ w T + q + 1
  budget : q * U ≤ w U
  reach : Wires → Wires
  inside : ∀ S, reach S ⊆ G
  growth : ∀ S, (reach S).card ≤ (S ∩ G).card * T
  closed : ∀ S R, Disjoint (S ∪ reach S) R → Disjoint (S ∪ reach S) (R ∪ reach R)
  H : Type
  hs : Finset H
  count : hs.card ≤ 2 ^ q
  term : H → Op V
  total : ∑ h ∈ hs, term h = M
  factors : ∀ S, Disjoint S bad →
    ∃ Z : Finset (GateOp L (reach S)), Z.card ≤ 2 ^ (S ∩ G).card ∧
      ∀ h ∈ hs, ∃ a ∈ Z, ∃ b, L.onW (G \ S) b ∧ term h = a.f * b

def Plan.combine (p : Plan L G M w T U) (d : Plan L K N v T U)
    (hp : p.bad.card + w U ≤ w T + p.q) (hd : d.bad.card + v U ≤ v T + d.q)
    (dis : Disjoint G K) : Plan L (G ∪ K) (M * N) (fun t => w t + v t) T U where
  bad := p.bad ∪ d.bad
  q := p.q + d.q
  loss := by have := card_union_le p.bad d.bad; omega
  budget := by rw [add_mul]; exact Nat.add_le_add p.budget d.budget
  reach := fun S => p.reach S ∪ d.reach S
  inside := fun S => union_subset_union (p.inside S) (d.inside S)
  growth := by
    intro S
    rw [inter_union_distrib_left, card_union_of_disjoint
      (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis)),
      add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (p.growth S) (d.growth S))
  closed := by
    intro S R h
    simp only [disjoint_union_left] at h
    have x := p.closed S R (disjoint_union_left.mpr ⟨h.1, h.2.1⟩)
    have y := d.closed S R (disjoint_union_left.mpr ⟨h.1, h.2.2⟩)
    simp only [disjoint_union_left] at x y ⊢
    simp only [disjoint_union_right] at x y ⊢
    exact ⟨⟨h.1, x.1.2, y.1.2⟩,
      ⟨h.2.1, x.2.2, disjoint_of_subset_left (p.inside S) (disjoint_of_subset_right (d.inside R) dis)⟩,
      ⟨h.2.2, disjoint_of_subset_left (d.inside S) (disjoint_of_subset_right (p.inside R) dis.symm), y.2.2⟩⟩
  H := p.H × d.H
  hs := p.hs ×ˢ d.hs
  count := by rw [card_product, pow_add]; exact Nat.mul_le_mul p.count d.count
  term := fun h => p.term h.1 * d.term h.2
  total := by rw [sum_product]; simp only [← mul_sum, ← sum_mul, p.total, d.total]
  factors := by
    intro S h
    obtain ⟨A, ca, fa⟩ := p.factors S (disjoint_union_right.mp h).1
    obtain ⟨B, cb, fb⟩ := d.factors S (disjoint_union_right.mp h).2
    refine ⟨(A ×ˢ B).image (fun z => z.1.join z.2), card_image_le.trans ?_, ?_⟩
    · rw [card_product, inter_union_distrib_left, card_union_of_disjoint
        (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right dis)),
        pow_add]
      exact Nat.mul_le_mul ca cb
    intro ij hij
    obtain ⟨a, ha, x, hx, ex⟩ := fa ij.1 (mem_product.mp hij).1
    obtain ⟨b, hb, y, hy, ey⟩ := fb ij.2 (mem_product.mp hij).2
    refine ⟨a.join b, mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩, x * y,
      L.mul (L.mono (by intro i hi; simp at hi ⊢; tauto) hx)
        (L.mono (by intro i hi; simp at hi ⊢; tauto) hy), ?_⟩
    have e := L.commute (disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right (d.inside S) dis)) hx b.forward.1
    change p.term ij.1 * d.term ij.2 = (a.f * b.f) * (x * y)
    rw [ex, ey, mul_assoc, ← mul_assoc x, e, mul_assoc b.f, mul_assoc]

/-- Small gates touching a block are absorbed. A middle gate discards its entire support. -/
theorem singlePlan (a : GateOp L G) (_hT : 3 ≤ T) (_hU : T < U) (h : G.card < U) :
    ∃ p : Plan L G a.f (mass G) T U, p.bad.card + mass G U ≤ mass G T + p.q := by
  let R := fun S : Wires => if Disjoint S G ∨ T ≤ G.card then ∅ else G
  let D := if T ≤ G.card then G else ∅
  have loss : D.card + mass G U ≤ mass G T + 0 := by
    simp [mass, D, Nat.not_le.mpr h]; split <;> simp
  let p : Plan L G a.f (mass G) T U := {
    bad := D
    q := 0
    loss := loss.trans (Nat.le_succ _)
    budget := by simp
    reach := R
    inside := by intro S; unfold R; split <;> simp
    growth := by
      intro S
      unfold R
      split
      · simp
      next nd =>
        have pos : 0 < (S ∩ G).card := card_pos.mpr (nonempty_iff_ne_empty.mpr
          (fun e => nd (.inl (disjoint_iff_inter_eq_empty.mpr e))))
        exact (lt_of_not_ge (fun ge => nd (.inr ge))).le.trans (Nat.le_mul_of_pos_left _ pos)
    closed := by
      intro S W hd
      apply disjoint_union_right.mpr
      refine ⟨hd, ?_⟩
      by_cases m : T ≤ G.card
      · simp [R, m]
      by_cases d : Disjoint S G
      · simp [R, d]; split <;> simp [d]
      have wg : Disjoint W G := (disjoint_union_left.mp (show Disjoint (S ∪ G) W by
        simpa [R, d, m] using hd)).2.symm
      simp [R, wg]
    H := Unit
    hs := {()}
    count := by simp
    term := fun _ => a.f
    total := by simp
    factors := by
      intro S hd
      by_cases d : Disjoint S G
      · refine ⟨{GateOp.id L _}, by simp [Nat.one_le_pow], fun _ _ =>
          ⟨_, mem_singleton_self _, a.f, L.mono ?_ a.forward.1, one_mul _ |>.symm⟩⟩
        exact fun i hi => mem_sdiff.mpr ⟨hi, disjoint_left.mp d.symm hi⟩
      · have m : ¬ T ≤ G.card := fun hm => d (by simpa [D, hm] using hd)
        have r : R S = G := if_neg (not_or.mpr ⟨d,m⟩)
        rw [r]
        exact ⟨{a}, by simp [Nat.one_le_pow], fun _ _ =>
          ⟨a, mem_singleton_self _, 1, L.one _, (mul_one _).symm⟩⟩ }
  exact ⟨p, loss⟩

theorem largePlan (a : GateOp L G) {c : ℕ} (_hc : c ∈ G) (F : Bool → Op V)
    (sum : F false + F true = a.f) (split : ∀ j, Split L G c (F j))
    (ht : 3 ≤ T) (hu : T < U) (h : U ≤ G.card) :
    ∃ p : Plan L G a.f (mass G) T U, p.bad.card + mass G U ≤ mass G T + p.q := by
  have loss : ({c} : Wires).card + mass G U ≤ mass G T + 1 := by
    simp [mass, h, hu.le.trans h, Nat.add_comm]
  let p : Plan L G a.f (mass G) T U := {
    bad := {c}
    q := 1
    loss := loss.trans (Nat.le_succ _)
    budget := by simp [mass, h]
    reach := fun S => S ∩ G
    inside := fun _ => inter_subset_right
    growth := fun _ => Nat.le_mul_of_pos_right _ (by omega)
    closed := by
      intro S R hd
      exact disjoint_of_subset_right (union_subset (Subset.refl _) inter_subset_left) hd
    H := Bool
    hs := {false, true}
    count := by decide
    term := F
    total := by simpa using sum
    factors := by
      intro S hd
      have nc : c ∉ S := by simpa using hd
      by_cases e : (S ∩ G) = ∅
      · refine ⟨{GateOp.id L _}, by simp [Nat.one_le_pow], fun j _ => ?_⟩
        obtain ⟨b, x, hx, ex⟩ := split j S nc
        refine ⟨_, mem_singleton_self _, F j, ?_, (one_mul _).symm⟩
        rw [ex]
        exact L.mul (L.mono (by simp [e]) b.forward.1) hx
      · choose b hb using fun j => split j S nc
        refine ⟨{b false, b true}, ?_, fun j _ => ⟨b j, by cases j <;> simp, hb j⟩⟩
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        exact (card_insert_le _ _).trans (by
          rw [card_singleton]; exact Nat.pow_le_pow_right (by decide : 0 < 2) pos) }
  exact ⟨p, loss⟩

theorem Layer.plan (l : Layer L G M w) (ht : 3 ≤ T) (hu : T < U) :
    ∃ p : Plan L G M w T U, p.bad.card + w U ≤ w T + p.q := by
  induction l with
  | small a h => exact singlePlan a ht hu (by omega)
  | @controlled G a c hc F sum split =>
    by_cases h : U ≤ G.card
    · exact largePlan a hc F sum split ht hu h
    · exact singlePlan a ht hu (by omega)
  | parallel _ _ dis i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨d,hd⟩ := j
    refine ⟨p.combine d hp hd dis, ?_⟩
    simp only [Plan.combine]
    have := card_union_le p.bad d.bad
    omega

/-- Allow a single local postselection as a separate layer. -/
inductive Stage (L : Net V) : Wires → Op V → (ℕ → ℕ) → Prop
  | gates {G : Wires} {M : Op V} {w : ℕ → ℕ} (l : Layer L G M w) : Stage L G M w
  | post (i : ℕ) (A : Op V) (loc : L.onW {i} A) : Stage L {i} A (mass {i})

theorem Stage.plan (l : Stage L G M w) (ht : 3 ≤ T) (hu : T < U) :
    Nonempty (Plan L G M w T U) := by
  cases l with
  | gates l => exact ⟨(l.plan ht hu).choose⟩
  | post i A loc =>
    refine ⟨{
      bad := {i}
      q := 0
      loss := by simp [mass, show ¬ U ≤ 1 by omega]
      budget := by simp
      reach := fun _ => ∅
      inside := by simp
      growth := by simp
      closed := by simp
      H := Unit
      hs := {()}
      count := by simp
      term := fun _ => M
      total := by simp
      factors := by
        intro S hd
        refine ⟨{GateOp.id L _}, by simp [Nat.one_le_pow], fun _ _ =>
          ⟨_, mem_singleton_self _, M, L.mono ?_ loc, (one_mul _).symm⟩⟩
        exact fun j hj => mem_sdiff.mpr ⟨hj, disjoint_left.mp hd.symm hj⟩ }⟩

theorem Stage.cost (l : Stage L G M w) (t : ℕ) : w t ≤ w 0 := by
  cases l with
  | post => simp [mass]; split <;> simp
  | gates l =>
    induction l with
    | small | controlled => simp [mass]; split <;> simp
    | parallel _ _ _ i j => exact Nat.add_le_add i j

end WideOR
