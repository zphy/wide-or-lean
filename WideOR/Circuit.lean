import WideOR.Selection
open Finset
noncomputable section
namespace WideOR
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {G K : Wires} {M A N : Op V} {c d s t e : ℕ}

/-- Control factor followed by a product of one-wire unitaries.
For fanout use the projector on bit h and one X^h per target. -/
inductive Branch (L : Net V) (c : ℕ) : Wires → Op V → Prop
  | control (P : Op V) (loc : L.onW {c} P) : Branch L c {c} P
  | target {G : Wires} {M : Op V} (tail : Branch L c G M)
      (i : ℕ) (fresh : i ∉ G) (a : GateOp L {i}) : Branch L c (insert i G) (a.f * M)

def GateOp.widen (a : GateOp L G) (h : G ⊆ K) : GateOp L K :=
  ⟨a.f, a.g, ⟨L.mono h a.forward.1, a.forward.2⟩,
   ⟨L.mono h a.backward.1, a.backward.2⟩, a.fg, a.gf⟩

def GateOp.inv (a : GateOp L G) : GateOp L G := ⟨a.g,a.f,a.backward,a.forward,a.gf,a.fg⟩

theorem Branch.split (b : Branch L c G M) : Split L G c M := by
  intro S nc
  induction b with
  | control P loc =>
    exact ⟨GateOp.id _ _, P, L.mono (by simp [nc]) loc, (one_mul _).symm⟩
  | @target G M _ i _fresh a ih =>
    obtain ⟨u, x, lx, eq⟩ := ih
    by_cases hi : i ∈ S
    · have h : ({i} : Wires) ∪ (S ∩ G) ⊆ S ∩ insert i G := by
        intro j hj
        rcases mem_union.mp hj with hj | hj
        · rw [mem_singleton.mp hj]; simp [hi]
        · simp at hj ⊢; tauto
      refine ⟨(a.join u).widen h, x, L.mono (by intro j hj; simp at hj ⊢; tauto) lx, ?_⟩
      change a.f * M = a.f * u.f * x
      rw [eq, mul_assoc]
    · have dis : Disjoint ({i} : Wires) (S ∩ G) := by simp [hi]
      refine ⟨u.widen (by intro j hj; simp at hj ⊢; tauto), a.f * x,
        L.mul (L.mono (by simp [hi]) a.forward.1)
          (L.mono (by intro j hj; simp at hj ⊢; tauto) lx), ?_⟩
      change a.f * M = u.f * (a.f * x)
      rw [eq, ← mul_assoc, L.commute dis a.forward.1 u.forward.1, mul_assoc]

/-- Syntax for an ordinary layer. A controlled product must be a self-inverse
unitary. A CNOT also fits the bounded-arity constructor. -/
inductive Round (L : Net V) : Wires → Op V → Prop
  | small {G : Wires} (a : GateOp L G) (size : G.card ≤ 2) : Round L G a.f
  | fan {G : Wires} (a : GateOp L G) (rev : a.g = a.f) (c : ℕ) (hc : c ∈ G)
      (F : Bool → Op V) (sum : F false + F true = a.f)
      (parts : ∀ j, Branch L c G (F j)) : Round L G a.f
  | parallel {G K : Wires} {M N : Op V} (left : Round L G M) (right : Round L K N)
      (dis : Disjoint G K) : Round L (G ∪ K) (M * N)

theorem Round.both (l : Round L G M) :
    ∃ w : ℕ → ℕ, w 0 = G.card ∧ Layer L G M w ∧ ∃ R : Op V,
      Layer L G R w ∧ R * M = 1 ∧ ∀ x, ‖R x‖ = ‖x‖ := by
  induction l with
  | small a sz =>
    exact ⟨_, by simp [mass], .small a sz, a.g, .small a.inv sz, a.gf, a.backward.2⟩
  | fan a rev c hc F sum parts =>
    have h := Layer.controlled a c hc F sum (fun j => (parts j).split)
    exact ⟨_, by simp [mass], h, a.g, by rw [rev]; exact h, a.gf, a.backward.2⟩
  | @parallel G K M N _ _ dis i j =>
    obtain ⟨w, hw, p, R, pr, ri, nr⟩ := i
    obtain ⟨v, hv, q, S, qs, si, ns⟩ := j
    refine ⟨fun t => w t + v t, by simp only [hw, hv, card_union_of_disjoint dis],
      .parallel p q dis, S * R, ?_, ?_, fun x => (ns _).trans (nr x)⟩
    · have h := Layer.parallel qs pr dis.symm
      rwa [union_comm, show (fun t => v t + w t) = (fun t => w t + v t) from
        funext fun _ => Nat.add_comm _ _] at h
    · rw [mul_assoc, ← mul_assoc R, ri, one_mul, si]

/-- First index bounds depth. Second index is the sum of all arities. -/
inductive Circuit (L : Net V) (Ω : Wires) : ℕ → ℕ → Op V → Prop
  | nil {d : ℕ} : Circuit L Ω d 0 1
  | step {G : Wires} {A M : Op V} {d s : ℕ} (wires : G ⊆ Ω) (a : Round L G A)
      (tail : Circuit L Ω d s M) : Circuit L Ω (d+1) (G.card + s) (M * A)

theorem Run.seq (p : Run L d s M) (q : Run L e t N) : Run L (d+e) (s+t) (N*M) := by
  induction p with
  | @nil d =>
    simp only [zero_add, mul_one]
    have weaken : ∀ {e t N}, Run L e t N → Run L (d+e) t N := by
      intro e t N h
      induction h with
      | nil => exact .nil
      | step a _ ih => exact .step a ih
    exact weaken q
  | step a _ ih =>
    rw [Nat.succ_add, Nat.add_assoc, ← mul_assoc]
    exact .step a ih

variable {Ω : Wires}

theorem Circuit.volume (p : Circuit L Ω d s M) : s ≤ d * Ω.card := by
  induction p with
  | nil => exact Nat.zero_le _
  | step sub _ _ ih =>
    rw [Nat.succ_mul, Nat.add_comm _ Ω.card]
    exact Nat.add_le_add (card_le_card sub) ih

theorem Circuit.both (p : Circuit L Ω d s M) :
    Run L d s M ∧ ∃ R : Op V, Run L d s R ∧ R * M = 1 ∧ ∀ x, ‖R x‖ = ‖x‖ := by
  induction p with
  | nil => exact ⟨.nil, 1, .nil, one_mul _, fun _ => rfl⟩
  | @step G A M d s _ a _ ih =>
    obtain ⟨w, hw, f, B, b, ba, nb⟩ := a.both
    obtain ⟨m, R, r, rm, nr⟩ := ih
    rw [← hw]
    refine ⟨.step (.gates f) m, B * R, ?_, ?_, fun x => (nb _).trans (nr x)⟩
    · have single : Run L 1 (w 0 + 0) (1 * B) := .step (.gates b) .nil
      rw [Nat.add_zero, one_mul] at single
      rw [Nat.add_comm (w 0)]
      exact r.seq single
    · rw [mul_assoc, ← mul_assoc R, rm, one_mul, ba]

end WideOR
