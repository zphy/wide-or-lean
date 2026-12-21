import WideOR.Upper.Diagonal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace WideOR.Upper

def BuiltBlock (s n : ℕ) (W : Finset (Fin n) → Test (Seed s n)) :=
  ∃ hb : 0 < width s n, ∃ fit : n ≤ blocks s n * width s n,
    ∃ f : Slots n → Fin (2*blocks s n), Function.Injective (fun j => (j.1,f j)) ∧
      W = blockFamily hb fit f

theorem explicit_tests {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Finset (Fin n) → Test (Seed s n),
      BuiltBlock s n W ∧ Clean W ∅ (origin s n) (blockError s n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  filter_upwards [block_parameters j] with n h
  obtain ⟨b,m,r,rfl,rfl,hb,fit,room,err⟩ := h
  obtain ⟨f,inj,bound⟩ := blockDesign hb fit room
  refine ⟨blockFamily hb fit f,⟨hb,fit,f,inj,rfl⟩,clean_of_coherent _ _ _ ?_⟩
  apply finish _ _ _ (exp_pos _).le err (block_empty hb fit f)
  intro D ne
  rw [blockFamily,origin,diagonal_return]
  exact bound D (nonempty_iff_ne_empty.mpr ne)

theorem eventual_power {s : ℕ} (hs : 1 ≤ s) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, blockError s n ≤ 1/(n:ℝ)^a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  filter_upwards [iter_le j,(iter_grows (j+1)).eventually (eventually_gt_atTop 0),
    (iter_grows (j+2)).eventually (eventually_gt_atTop 0),
    (iter_grows 2).eventually (eventually_ge_atTop 100000),
    (iter_grows 1).eventually (eventually_ge_atTop (a:ℝ)),eventually_gt_atTop 0]
    with n ub p q big large hn
  let x := log (log n)
  let y := iterLog (j+2) n
  change 100000 ≤ x at big
  change (a:ℝ) ≤ log n at large
  change 0 < y at q
  have lx : y ≤ x := log_le_log p ub
  have logpos := p.trans_le ub
  have e : exp x = log n := exp_log logpos
  have b : 2*x ≤ log n / (8192*y) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have c := pow_div_factorial_le_exp x (by linarith) 3
    norm_num [Nat.factorial] at c
    rw [e] at c
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg x)]
  have d := exp_le_exp.mpr b
  rw [two_mul,exp_add,e] at d
  unfold blockError
  rw [exp_neg,one_div]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  rw [← exp_log (by positivity : (0:ℝ) < (n:ℝ)^a),exp_le_exp,log_pow]
  exact (mul_le_mul_of_nonneg_right large logpos.le).trans d

def Meets (s n : ℕ) (ε : ℝ) :=
  ∃ W : Finset (Fin n) → Test (Seed s n), BuiltBlock s n W ∧
    Accurate (completed s n W) ∅ (zeros s n) ε

theorem explicit_block {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, Meets s n (blockError s n) := by
  filter_upwards [explicit_tests hs] with n h
  obtain ⟨W,b,g⟩ := h
  exact ⟨W,b,completed_good g⟩

/-- A single cutoff works for all lengths. The small cases call the
exact weight-compression oracle directly. This is an existence result
for the cutoff, with no algorithm for finding the least such cutoff. -/
theorem all_lengths {s : ℕ} (hs : 1 ≤ s) (a : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n →
      if n < N then Accurate (exactSeed n) ∅ (emptyProbes (bitsNeeded n)) (1/(n:ℝ)^a)
      else Meets s n (min (blockError s n) (1/(n:ℝ)^a)) := by
  obtain ⟨N,h⟩ := eventually_atTop.1 ((explicit_block hs).and (eventual_power hs a))
  refine ⟨N,fun n hn => ?_⟩
  split
  · intro v hv
    exact (seed_correct n v hv).trans (by rw [zero_mul]; positivity)
  · next nn =>
    obtain ⟨u,l⟩ := h n (le_of_not_gt nn)
    rwa [min_eq_left l]

end WideOR.Upper
