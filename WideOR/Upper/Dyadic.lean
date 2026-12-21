import WideOR.Upper.FanLayers
import WideOR.Upper.Scale

open Finset Filter Real
noncomputable section
namespace WideOR.Upper.Layers

/-- Binary expansion, allowing a full block of size 2^w. -/
theorem power_parts (w d : ℕ) (le : d ≤ 2^w) :
    ∃ J ⊆ range (w+1), ∑ i ∈ J, 2^i = d := by
  suffices h : ∀ r n : ℕ, n < 2^r → ∃ J ⊆ range r, ∑ i ∈ J, 2^i = n from
    h _ d (by
      rw [pow_succ]
      have : 0 < 2^w := by positivity
      omega)
  intro r
  induction r with
  | zero =>
    intro n hn
    simp at hn
    exact ⟨∅,empty_subset _,by simp [hn]⟩
  | succ r ih =>
    intro n hn
    rw [pow_succ] at hn
    by_cases small : n < 2^r
    · obtain ⟨J,h,e⟩ := ih _ small
      exact ⟨J,h.trans (range_mono (by omega)),e⟩
    obtain ⟨J,h,e⟩ := ih (n-2^r) (by omega)
    have no : r ∉ J := fun hr => Nat.lt_irrefl _ (mem_range.mp (h hr))
    refine ⟨insert r J,?_,by rw [sum_insert no,e]; omega⟩
    rw [range_add_one]
    exact insert_subset_insert _ h

/-- Fan out a control z into w+1 fresh zeros, apply these phases in
parallel on the indicated copies, and undo the fanout. The two fans
restore every copy. This also works for an incomplete last block. -/
theorem dyadic_control (w d : ℕ) (le : d ≤ 2^w) :
    ∃ J ⊆ range (w+1), J.card ≤ w+1 ∧ ∀ z : Bool,
      (∏ i ∈ J, cis (π/2^(w+1-i) * bit z)) =
        cis ((π / (↑(2^w : ℕ) : ℝ) / 2 * bit z) * d) := by
  obtain ⟨J,h,e⟩ := power_parts w d le
  refine ⟨J,h,(card_le_card h).trans (by simp),fun z => ?_⟩
  let a := π / (↑(2^w : ℕ) : ℝ) / 2 * bit z
  have part (i : ℕ) (hi : i ∈ J) : cis (π/2^(w+1-i) * bit z) = cis a ^ (2^i : ℕ) := by
    have lt := mem_range.mp (h hi)
    rw [cis_times]
    congr 1
    unfold a
    push_cast
    rw [show (2:ℝ)^(w+1-i) = 2^(w+1)/2^i from pow_sub₀ _ (by norm_num) lt.le,pow_succ]
    field_simp
  rw [prod_congr rfl part,prod_pow_eq_pow_sum,e,cis_times]

/-- Charge two extra fans and at most w+1 single-qubit gates on
each side of the seed call. This also covers the extra copies. -/
def dyadicExtra (s n : ℕ) :=
  2 * blocks s n * (3 * iterBits (s+1) n + 5)

theorem dyadic_cost (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, (dyadicExtra s n : ℝ) ≤
      budget s n (2*(3*4^(s+1)+5)) := by
  filter_upwards [iter_compare (s+1),
    (iter_grows (s+1)).eventually (eventually_ge_atTop 1)] with n hi big
  unfold dyadicExtra budget
  push_cast
  have small : 3*(iterBits (s+1) n : ℝ)+5 ≤ (3*4^(s+1)+5)*iterLog (s+1) n := by
    linarith
  linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) (blocks s n))]

end WideOR.Upper.Layers
