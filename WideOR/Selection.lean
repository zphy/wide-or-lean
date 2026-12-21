import WideOR.Advance
open Finset
noncomputable section
namespace WideOR

/-- A sequence of at most d stages with exact total arity s. -/
inductive Run {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Net V) :
    ℕ → ℕ → Op V → Prop
  | nil {d : ℕ} : Run L d 0 1
  | step {d s : ℕ} {G : Wires} {A M : Op V} {w : ℕ → ℕ}
      (a : Stage L G A w) (tail : Run L d s M) : Run L (d+1) (w 0 + s) (M * A)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {J G : Wires} {M A P : Op V} {X : ℕ → Op V} {B r d C q s : ℕ}

def Finish (L : Net V) (X : ℕ → Op V) (M : Op V) (J : Wires) :=
  ∃ D ⊆ J, ∃ B r q, 0 < r ∧ q * r < D.card ∧ Nonempty (Cut L X M D B r q)

/-- K pays both for the threshold and for each previously expanded bit. -/
def Enough (d C B r K : ℕ) :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Net V}
    {X : ℕ → Op V} {P M : Op V} {J : Wires} {q s : ℕ},
    Cut L X P J B r q → Run L d s M → s ≤ C * J.card →
    (q+1) * K < J.card → Finish L X (M * P) J

private theorem stop (c : Cut L X P J B r q) (hr : 0 < r) {K : ℕ}
    (hk : r ≤ K) (h : (q+1) * K < J.card) : Finish L X (1 * P) J := by
  rw [one_mul]
  exact ⟨J, Subset.rfl, B, r, q, hr, lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ _) hk) h, ⟨c⟩⟩

private theorem charge {x U n k C : ℕ} (budget : x * U ≤ C * n)
    (hu : C * k ≤ U) : x * k ≤ n ∨ C = 0 := by
  by_cases hc : C = 0
  · exact Or.inr hc
  left
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hu).trans budget

private theorem allowance {x U n k C : ℕ} (budget : x * U ≤ C * n)
    (hu : (C+1) * k ≤ U) : x * k ≤ n := by
  exact (charge (budget.trans (Nat.mul_le_mul_right n (Nat.le_succ C))) hu).resolve_right
    (Nat.succ_ne_zero _)

/-- Try an interval starting at T. If it is too heavy, the remaining mass
budget j decreases by one. All cutoffs are chosen before seeing a layer. -/
private theorem intervals (d C B r : ℕ) (hr : 0 < r)
    (ih : ∀ C B r, 0 < r → ∃ K, Enough d C B r K)
    (j T : ℕ) (ht : 3 ≤ T) :
    ∃ K : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Net V}
      {X : ℕ → Op V} {P A M : Op V} {J G : Wires} {q s : ℕ} {w : ℕ → ℕ},
      Cut L X P J B r q → Stage L G A w → Run L d s M →
      w 0 + s ≤ C * J.card → 4 * w T ≤ j * J.card →
      (q+1) * K < J.card → Finish L X (M * A * P) J := by
  let W := width B T
  let F := 2 * W
  obtain ⟨k, hk⟩ := ih (C * F) W (r * 2 ^ B) (by positivity)
  let U := T + 1 + (C+1) * (8 + 2 * (k * F))
  have hu : T < U := by unfold U; omega
  have nextTry : ∃ K : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Net V}
      {X : ℕ → Op V} {P A M : Op V} {J G : Wires} {q s : ℕ} {w : ℕ → ℕ},
      Cut L X P J B r q → Stage L G A w → Run L d s M →
      w 0 + s ≤ C * J.card → 4 * w U + J.card < 4 * w T →
      4 * w T ≤ j * J.card → (q+1) * K < J.card → Finish L X (M * A * P) J := by
    cases j with
    | zero => exact ⟨0, by intros; simp_all only [zero_mul]; omega⟩
    | succ j =>
      obtain ⟨K, hK⟩ := intervals d C B r hr ih j U (by omega)
      refine ⟨K, ?_⟩
      intro V _ _ L X P A M J G q s w c a tail cost heavy m small
      rw [Nat.succ_mul j] at m
      exact hK c a tail cost (by omega) small
  obtain ⟨K, hK⟩ := nextTry
  let R := 8 + 2 * (k * F) + K
  refine ⟨R, ?_⟩
  intro V _ _ L X P A M J G q s w c a tail cost m small
  by_cases gap : 4 * w T ≤ 4 * w U + J.card
  · obtain ⟨p⟩ := a.plan ht hu
    have n : 8 < J.card := lt_of_le_of_lt (show 8 ≤ (q+1) * R from
      (show 8 ≤ R by unfold R; omega).trans (Nat.le_mul_of_pos_left _ (by omega))) small
    have budget := p.budget.trans ((a.cost U).trans ((Nat.le_add_right _ _).trans cost))
    have paid : p.q * (8 + 2 * (k * F)) ≤ J.card := allowance budget (Nat.le_add_left _ _)
    rw [mul_add, ← mul_assoc p.q 2, mul_comm p.q 2, mul_assoc 2] at paid
    have few : 2 * p.bad.card ≤ J.card := by have := p.loss; omega
    obtain ⟨D, sub, num, ⟨c'⟩⟩ := advance c p few
    change J.card ≤ D.card * F at num
    have room : (q+p.q+1) * k < D.card := by
      have old : (q+1) * (2 * (k * F)) < J.card := lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (show 2 * (k * F) ≤ R by unfold R; omega)) small
      rw [mul_left_comm] at old
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le F)
      rw [mul_assoc, show q + p.q + 1 = q + 1 + p.q by omega, add_mul]
      omega
    have price : s ≤ C * F * D.card := calc
      _ ≤ C * J.card := (Nat.le_add_left _ _).trans cost
      _ ≤ C * (D.card * F) := Nat.mul_le_mul_left _ num
      _ = _ := by ring
    obtain ⟨E, ed, rest⟩ := hk c' tail price room
    rw [mul_assoc]
    exact ⟨E, ed.trans sub, rest⟩
  · exact hK c a tail cost (lt_of_not_ge gap) m
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (show K ≤ R by unfold R; omega)) small)
termination_by j

theorem selection (d C B r : ℕ) (hr : 0 < r) : ∃ K, Enough d C B r K := by
  induction d generalizing C B r with
  | zero =>
    refine ⟨r, ?_⟩
    intro V _ _ L X P M J q s c run cost small
    cases run
    exact stop c hr le_rfl small
  | succ d ih =>
    obtain ⟨K, hK⟩ := intervals d C B r hr ih (4*C) 3 le_rfl
    refine ⟨K+r, ?_⟩
    intro V _ _ L X P M J q s c run cost small
    cases run with
    | nil => exact stop c hr (Nat.le_add_left _ _) small
    | @step _ s G A M w a tail =>
      apply hK c a tail cost
      · rw [mul_assoc]
        exact Nat.mul_le_mul_left _ ((a.cost 3).trans ((Nat.le_add_right _ _).trans cost))
      · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) small

end WideOR
