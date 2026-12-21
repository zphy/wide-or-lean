import WideOR.Upper.Spin

open Finset Real
open scoped Classical
noncomputable section
namespace WideOR.Upper

/-- One selected position. The underlying Pauli, up to scalar phase,
has X at site and Z on the support of sign. -/
structure Port (S : Type) where
  site : S
  sign : S → Bool
  label : ℕ

namespace Port
variable {S : Type} (p : Port S)

def op (scale : ℝ) (i : S) : Spin where
  x := decide (p.site = i)
  z := p.sign i
  angle := if p.site = i then scale * 2^p.label else 0
  scalar := if p.site = i ∧ p.sign i then Complex.I else 1
  unit := by split <;> simp

def Valid (n : ℕ) (ps : List (Port S)) :=
  (ps.map Port.label).Nodup ∧ (∀ p ∈ ps, p.label < n) ∧
    (ps.map (fun p => (p.site,p.sign))).Nodup

def localWord (scale : ℝ) (ps : List (Port S)) (i : S) :=
  word (ps.map fun p => p.op scale i)

private theorem filtered (scale : ℝ) (ps : List (Port S)) (i : S) :
    (localWord scale ps i).angle =
      (localWord scale (ps.filter fun p => decide (p.site = i)) i).angle := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold localWord at ih
    by_cases e : p.site = i
    · simp [localWord,word,Spin.thenOp,op,e]; exact ih
    · simp [localWord,word,Spin.thenOp,op,e]; exact ih

theorem angle {n : ℕ} {ps : List (Port S)} (v : Valid n ps)
    {scale : ℝ} (pos : 0 < scale) (i : S) :
    |(localWord scale ps i).angle| ≤ scale * 2^n ∧
    (∀ p ∈ ps, p.site = i → scale ≤ |(localWord scale ps i).angle|) := by
  let l := ps.filter fun p => decide (p.site = i)
  have h : l.Sublist ps := List.filter_sublist
  have rel : List.Forall₂ (fun (u : Spin) (j : ℕ) => j < n ∧ |u.angle| = scale * 2^j)
      (l.map fun p => p.op scale i) (l.map Port.label) := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro p hp
    have e := of_decide_eq_true (List.mem_filter.mp hp).2
    exact ⟨v.2.1 _ (h.subset hp), by simp [op,e,abs_of_pos pos]⟩
  obtain ⟨a,b⟩ := word_angle _ scale pos _ (v.1.sublist (h.map _)) rel
  rw [filtered]
  refine ⟨a, fun p hp e => b ?_⟩
  have mem : p ∈ l := List.mem_filter.mpr ⟨hp,decide_eq_true e⟩
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := fun p => p.op scale i) mem)

variable [Fintype S]

/-- Normalized trace of the ordered tensor product, written as the average
of its computational basis diagonal entries. -/
def trace (scale : ℝ) (ps : List (Port S)) := avg fun i => (localWord scale ps i).diag

theorem tr_site (scale : ℝ) (ps : List (Port S)) (i : S) :
    ‖trace scale ps‖ ≤ ‖(localWord scale ps i).tr‖ := by
  rw [trace,avg_eq,norm_prod]
  let f := fun j => ‖(localWord scale ps j).tr‖
  have h := prod_le_prod_of_subset_of_le_one (s := ({i} : Finset S)) (t := univ)
    (f := f) (subset_univ _) (fun _ _ => norm_nonneg _) (fun _ _ _ => Spin.tr_le _)
  rw [prod_singleton] at h
  exact h

theorem tr_one (scale : ℝ) : trace scale [p] = 0 := by
  have h := tr_site scale [p] p.site
  rw [Spin.norm_tr, if_pos (by simp [localWord,word,Spin.thenOp,op,Spin.identity])] at h
  exact norm_le_zero_iff.mp h

theorem tr_two {scale : ℝ} (p q : Port S) (diff : (p.site,p.sign) ≠ (q.site,q.sign))
    {δ : ℝ} (hδ : 0 ≤ δ) (bound : ∀ i, |(localWord scale [p,q] i).angle| ≤ δ) :
    ‖trace scale [p,q]‖ ≤ δ := by
  by_cases e : q.site = p.site
  · have d : p.sign ≠ q.sign := fun eq => diff (by rw [e,eq])
    obtain ⟨j,hj⟩ := Function.ne_iff.mp d
    apply (tr_site _ _ j).trans
    rw [Spin.norm_tr]
    split
    · exact hδ
    next =>
      have sign : (localWord scale [p,q] j).z = true := by
        simp [localWord, word, Spin.thenOp, op, Spin.identity, hj]
      rw [if_pos sign]
      exact abs_sin_le_abs.trans (bound j)
  · apply (tr_site _ _ p.site).trans
    rw [Spin.norm_tr, if_pos (by simp [localWord,word,Spin.thenOp,op,Spin.identity,e])]
    exact hδ

theorem tr_any {n : ℕ} {ps : List (Port S)} (v : Valid n ps) (ne : ps ≠ [])
    {scale : ℝ} (pos : 0 < scale) (small : scale * 2^n ≤ 1/4) :
    ‖trace scale ps‖ ≤ exp (-(scale^2/2)) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps ne
  obtain ⟨a,b⟩ := angle v pos p.site
  apply (tr_site _ _ p.site).trans
  apply (Spin.tr_perturb _ (a.trans small)).trans
  have m := pow_le_pow_left₀ pos.le (b p hp rfl) 2
  rw [sq_abs] at m
  exact exp_le_exp.mpr (by linarith)



theorem tr_pair {n : ℕ} {ps : List (Port S)} (v : Valid n ps) (h : ps.length = 2)
    {scale : ℝ} (pos : 0 < scale) : ‖trace scale ps‖ ≤ scale * 2^n := by
  obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp h
  have diff : (p.site,p.sign) ≠ (q.site,q.sign) := by
    have no := (List.nodup_cons.mp v.2.2).1
    exact fun e => no (by simp [e])
  exact tr_two p q diff (by positivity) (fun i => (angle v pos i).1)

end Port

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]

def active (ps : B → List (Port S)) := univ.filter fun j => ps j ≠ []
def pairs (ps : B → List (Port S)) := univ.filter fun j => (ps j).length = 2

def bellReturn (scale : ℝ) (d : A → ℕ) (ps : B → List (Port S)) :=
  parity d * ∏ j ∈ active ps, Port.trace scale (ps j)

/-- The two alternatives needed from the incidence graph. -/
theorem bell_bound {n r t : ℕ} (d : A → ℕ) (ps : B → List (Port S))
    (valid : ∀ j, Port.Valid n (ps j)) {scale : ℝ} (pos : 0 < scale)
    (small : scale * 2^n ≤ 1/4)
    (growth : (∀ i, Even (d i)) → (∀ j, (ps j).length ≠ 1) →
      r ≤ (pairs ps).card ∨ t ≤ (active ps).card) :
    ‖bellReturn scale d ps‖ ≤ max ((scale * 2^n)^r) (exp (-(scale^2/2) * t)) := by
  have nn : 0 ≤ max ((scale * 2^n)^r) (exp (-(scale^2/2) * t)) := by positivity
  unfold bellReturn
  by_cases even : ∀ i, Even (d i)
  · rw [parity_even even, one_mul, norm_prod]
    by_cases single : ∃ j, (ps j).length = 1
    · obtain ⟨j,hj⟩ := single
      have hj' : j ∈ active ps := mem_filter.mpr ⟨mem_univ _, by intro e; simp [e] at hj⟩
      rw [prod_eq_zero hj' (by
                              have ex : ∃ p, ps j = [p] := by
                                cases eq : ps j with
                                | nil => simp [eq] at hj
                                | cons p l =>
                                  simp [eq] at hj
                                  exact ⟨p, by rw [hj]⟩
                              obtain ⟨p,e⟩ := ex
                              rw [e,Port.tr_one,norm_zero])]
      exact nn
    rcases growth even (not_exists.mp single) with many | big
    · apply le_max_of_le_left
      obtain ⟨D,sub,num⟩ := exists_subset_card_eq many
      have inc : D ⊆ active ps := by
        intro i hi
        have h := (mem_filter.mp (sub hi)).2
        exact mem_filter.mpr ⟨mem_univ _, by intro e; simp [e] at h⟩
      have bound (i : B) (hi : i ∈ active ps) : ‖Port.trace scale (ps i)‖ ≤ 1 :=
        (Port.tr_any (valid i) (mem_filter.mp hi).2 pos small).trans
          (exp_le_one_iff.mpr (by linarith [sq_nonneg scale]))
      apply (prod_le_prod_of_subset_of_le_one inc (fun _ _ => norm_nonneg _)
        (fun i hi _ => bound i hi)).trans
      rw [← num]
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j hj => Port.tr_pair (valid j) (mem_filter.mp (sub hj)).2 pos)
    · apply le_max_of_le_right
      apply (prod_le_prod (g := fun _ => exp (-(scale^2/2))) (fun _ _ => norm_nonneg _) (fun j hj =>
        Port.tr_any (valid j) (mem_filter.mp hj).2 pos small)).trans
      rw [prod_const, ← Real.exp_nat_mul, mul_comm]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast big)
        (by linarith [sq_nonneg scale]))
  · push Not at even
    obtain ⟨i,hi⟩ := even
    rw [parity_odd hi,zero_mul,norm_zero]; exact nn
end WideOR.Upper
