import WideOR.Upper.Recurrence
import WideOR.Upper.Seeds

open Real Filter
noncomputable section
namespace WideOR.Upper

theorem count_range {s : ℕ} (_hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ countBits s n ∧ countBits s n ≤ n := by
  filter_upwards [(iter_grows s).eventually (eventually_ge_atTop 6),
    eventually_ge_atTop 6,width_bounds s] with n h hn wb
  have w := wb.1
  have large : 6 ≤ width s n := by exact_mod_cast h.trans w
  have k := Nat.div_mul_le_self n (width s n)
  unfold countBits blocks
  constructor
  · exact (show 2 ≤ 3*1 by decide).trans (Nat.mul_le_mul_left 3 (Nat.succ_pos _))
  · nlinarith [Nat.mul_le_mul_left (n / width s n) large]

def scaleFactor (B j : ℕ) : ℝ := 3 * 6^j * B * 4^(j+1)

theorem charge_budget (B : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, (charges B s (countBits s n) : ℝ) ≤ budget s n (scaleFactor B s) := by
  filter_upwards [iter_compare (s+1),count_range hs] with n hi bounds
  have e := estimate B s _ bounds.1
  have b := (show (iterBits (s+1) (countBits s n) : ℝ) ≤ iterBits (s+1) n by
    exact_mod_cast iter_mono (s+1) bounds.2).trans hi
  calc
    _ ≤ (6^s*(B:ℝ)) * countBits s n * iterBits (s+1) (countBits s n) := by exact_mod_cast e
    _ ≤ (6^s*(B:ℝ)) * countBits s n * (4^(s+1) * iterLog (s+1) n) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by unfold scaleFactor budget countBits; push_cast; ring

def workBits (s n : ℕ) := countBits s n + auxBits s (countBits s n)

theorem scratch_card (s n : ℕ) :
    Fintype.card (Scratch s n) = 2^workBits s n := by
  have e : Fintype.card (Seed s n) = 2^countBits s n := by
    rw [Fintype.card_congr (probeLabel s n)]
    simp [Probes]
  rw [Fintype.card_prod,e,workBits,pow_add,mul_comm]
  unfold seedTree
  rw [aux_card]

theorem work_le {s : ℕ} (hs : 1 ≤ s) (B : ℕ) (p : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (workBits s n : ℝ) ≤
      3 * (blocks s n : ℝ) + (charges B s (countBits s n) : ℝ) := by
  filter_upwards [count_range hs] with n range
  have a := (aux_le p range.1 s).2
  unfold workBits
  exact_mod_cast Nat.add_le_add_left a (countBits s n)

end WideOR.Upper
