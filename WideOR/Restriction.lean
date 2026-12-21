import WideOR.Selection
import WideOR.Witness
open Finset
noncomputable section
namespace WideOR

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Net V} {I : Wires} {d s : ℕ} {M : Op V} {ε : ℝ} {z : V}

def start (b : Data L I) (J : Wires) (sub : J ⊆ I) : Cut L b.X 1 J 1 1 0 where
  S := fun i => {i}
  size := by simp
  orig := by simp
  sep := by simp
  H := Unit
  hs := {()}
  count := by simp
  term := fun _ => 1
  total := by simp
  options := by
    intro i hi
    exact ⟨{b.X i}, by simp, by simpa using b.flip i (sub hi),
      fun _ _ => ⟨_, mem_singleton_self _, by simp⟩⟩

/-- Uniform over all wire algebras and all workspace dimensions. -/
theorem restricted (d : ℕ) (C α : ℝ) (_hc : 0 < C) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {L : Net V} {I : Wires} {s : ℕ} {M : Op V} {ε : ℝ} {z : V},
      n₀ ≤ I.card → (s : ℝ) ≤ C * I.card → Run L d s M →
      ∀ b : Data L I, ‖z‖ = 1 → Approx b I M z ε →
      (2 : ℝ) ^ (-(α * I.card)) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * C / α)
  obtain ⟨K, hK⟩ := selection d A 1 1 (by decide)
  obtain ⟨n, hn⟩ := exists_nat_gt (((K : ℝ) + 2) / α)
  refine ⟨n, ?_⟩
  intro V _ _ L I s M ε z big cost run b norm ap
  let m := ⌊α * I.card⌋₊
  have ge : (K : ℝ) + 2 < α * I.card := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp (hn.trans_le (by exact_mod_cast big))
  have lo : α * I.card < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (m : ℝ) ≤ α * I.card := Nat.floor_le (by positivity)
  have kg : K < m := by exact_mod_cast (show (K : ℝ) < m by linarith)
  have fit : m ≤ I.card := by
    exact_mod_cast hi.trans (mul_le_of_le_one_left (by positivity) hu)
  have price : s ≤ A * m := by
    have am : α * I.card ≤ 2 * m := by linarith
    have h1 := mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hA).le (Nat.cast_nonneg I.card)
    have h2 := mul_le_mul_of_nonneg_left am (Nat.cast_nonneg A)
    exact_mod_cast (show (s : ℝ) ≤ (A : ℝ) * m by linarith)
  obtain ⟨J, ji, cj⟩ := exists_subset_card_eq fit
  obtain ⟨D, dj, B, r, q, hr, hq, ⟨c⟩⟩ :=
    hK (start b J ji) run (by rwa [cj]) (by simpa [cj] using kg)
  have e := separate b c (dj.trans ji) hr hq norm (by
    rw [mul_one]
    exact fun x hx => ap x (hx.trans (dj.trans ji)))
  have dn : (D.card : ℝ) ≤ α * I.card := le_trans
    (by exact_mod_cast ((card_le_card dj).trans_eq cj) : (D.card : ℝ) ≤ m) hi
  calc
    _ ≤ (2 : ℝ) ^ (-(D.card : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg dn)
    _ = 1 / 2 ^ D.card := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

end WideOR
