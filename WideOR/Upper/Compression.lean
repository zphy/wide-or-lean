import WideOR.Upper.Lift
import WideOR.Upper.Realize

open Finset Real
open scoped Classical
noncomputable section
namespace WideOR.Upper

def weightPhase (m w : ℕ) (y : Fin m → Bool) : ℂ :=
  ∏ j, if y j then cis (π*w / 2^j.val) else 1

theorem cis_odd {w : ℕ} (h : Odd w) : cis (π*w) = -1 := by
  have e : cis (π*w) = Complex.exp (π * Complex.I) ^ w := by
    rw [← Complex.exp_nat_mul]
    unfold cis
    push_cast
    ring_nf
  rw [e,Complex.exp_pi_mul_I,h.neg_one_pow]

theorem one_probe {m w : ℕ} (pos : 0 < w) (size : w < 2^m) :
    ∃ i : Fin m, cis (π*w/2^i.val) = -1 := by
  obtain ⟨j,r,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have rpos : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
  have lt : j < m := by
    by_contra! h
    have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_mul_of_pos_right _ rpos)
    omega
  let i : Fin m := ⟨j,lt⟩
  have fac : cis (π*w/2^i.val) = -1 := by
    rw [e]
    push_cast
    rw [show π*(2^j * (r:ℝ))/2^i.val = π*r by
      change π*(2^j * (r:ℝ))/2^j = π*r
      field_simp]
    exact cis_odd odd
  exact ⟨i,fac⟩

/-- A nonzero weight below 2^m has a dyadic valuation strictly below m.
That probe contributes a zero factor to the complete return amplitude. -/
theorem exact_compression {m w : ℕ} (pos : 0 < w) (size : w < 2^m) :
    mean (weightPhase m w) = 0 := by
  obtain ⟨i,fac⟩ := one_probe pos size
  let g := fun (i : Fin m) (b : Bool) => if b then cis (π*w/2^i.val) else 1
  unfold mean weightPhase
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) g]
  have e0 : ∑ b, g i b = 0 := by simp [g,fac]
  rw [prod_eq_zero (mem_univ i) e0,zero_div]

variable {A : Type} [Fintype A]

def countMask (y z : A → Bool) : ℕ := ∑ i, if z i then (y i).toNat else 0

def xorValue (y z : A → Bool) : ℕ := countMask y z % 2

theorem parity_sign (y z : A → Bool) :
    ∏ i, (if z i then (-1:ℂ)^(y i).toNat else 1) =
      1 - 2 * (xorValue y z : ℂ) := by
  have eq (i : A) : (if z i then (-1:ℂ)^(y i).toNat else 1) =
      (-1:ℂ)^(if z i then (y i).toNat else 0) := by split <;> simp
  simp only [eq,Finset.prod_pow_eq_pow_sum]
  change (-1:ℂ)^(countMask y z) = _
  unfold xorValue
  rcases Nat.even_or_odd (countMask y z) with h|h
  · simp [h.neg_one_pow,Nat.even_iff.mp h]
  · rw [h.neg_one_pow,Nat.odd_iff.mp h]; norm_num

/-- Including the empty subset changes nothing since its XOR is zero.
This form also covers the empty register. -/
theorem fourier_or (y : A → Bool) :
    2 * (∑ z : A → Bool, xorValue y z) =
      if y = (fun _ => false) then 0 else 2^Fintype.card A := by
  by_cases zero : y = fun _ => false
  · simp [zero,xorValue,countMask]
  have one : ∃ i, y i = true := by
    by_contra! no
    exact zero (funext fun i => by simpa using no i)
  obtain ⟨i,hi⟩ := one
  have eq := parity_odd (d := fun i => (y i).toNat) (i := i) (by simp [hi])
  unfold parity avg at eq
  have a := (div_eq_zero_iff.mp eq).resolve_right (pow_ne_zero _ (by norm_num))
  simp only [parity_sign y,Finset.sum_sub_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at a
  rw [if_neg zero]
  have b := (sub_eq_zero.mp a).symm
  simp only [Fintype.card_fun,Fintype.card_bool] at b
  exact_mod_cast b

end WideOR.Upper
