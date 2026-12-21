import WideOR.Upper.FanLayers

noncomputable section
open Real Finset
open scoped Classical
namespace WideOR.Upper.Layers

/-- CNOT after a right Hadamard equals CZ before it, at each entry.
The left control bit remains unchanged. -/
theorem append_edge (l r u : Bool) :
    hentry (u ^^ l) r = hentry u r * (if l && r then -1 else 1) := by
  rw [hsign]; cases l <;> cases r <;> simp

/-- The local factor of K on the addressed site is diagonal after
combining L with the right Hadamard. The product of neighbor Z signs
is q. Other CZ edges contribute a common scalar on this slice. -/
def frame (t : ℝ) (q : ℂ) (a b : Bool) :=
  if a = b then cis (if b then -(t/2) else t/2) * (if b then q else 1) else 0

theorem local_frame (t : ℝ) (q : ℂ) (sq : q*q = 1) (a b : Bool) :
    frame t q (!a) b = frame t q a (!b) * (q * cis (if b then -t else t)) := by
  cases a <;> cases b <;> simp [frame]
  · rw [mul_left_comm,← cis_add,show t/2 + -t = -(t/2) by ring,mul_comm]
  · rw [show cis (-(t/2))*q*(q*cis t) = cis (-(t/2))*cis t*(q*q) by ring,
        sq,mul_one,← cis_add,show -(t/2)+t = t/2 by ring]

theorem quarter : cis (π/2) = Complex.I := by
  unfold cis
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem minus_quarter : cis (-(π/2)) = -Complex.I := by
  unfold cis
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,
    Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp

variable {S : Type} [Fintype S]

def turn (p : Port S) (t : ℝ) := (if p.sign p.site then π/2 else 0) + t*2^p.label

def neighbors (p : Port S) (x : S → Bool) :=
  ∏ i ∈ univ.erase p.site, if p.sign i && x i then (-1:ℂ) else 1

theorem neighbor_sq (p : Port S) (x : S → Bool) : neighbors p x * neighbors p x = 1 := by
  unfold neighbors
  rw [← prod_mul_distrib]
  apply prod_eq_one; intro i _; split <;> simp

omit [Fintype S] in
theorem turn_amp (p : Port S) (t : ℝ) (b : Bool) :
    (p.op t p.site).amp b = cis (if b then -turn p t else turn p t) := by
  cases b <;> cases h : p.sign p.site <;>
    simp [Port.op,Spin.amp,turn,h,cis_add,quarter,minus_quarter]
  exact mul_comm _ _

theorem port_amp (p : Port S) (t : ℝ) (x : S → Bool) :
    ∏ i, (p.op t i).amp (x i) = neighbors p x * cis
      (if x p.site then -turn p t else turn p t) := by
  rw [← prod_erase_mul _ _ (mem_univ p.site),turn_amp]
  apply congrArg (· * _)
  unfold neighbors
  apply prod_congr rfl; intro i hi
  have h := (mem_erase.mp hi).1
  simp [Port.op,Spin.amp,h.symm]

/-- Entrywise X K = K P for the addressed site and its neighborhood,
including the Y phase. The untouched factors are common to both sides. -/
theorem port_frame (p : Port S) (t : ℝ) (x : S → Bool) (a : Bool) :
    frame (turn p t) (neighbors p x) (!a) (x p.site) =
      frame (turn p t) (neighbors p x) a (!(x p.site)) *
        ∏ i, (p.op t i).amp (x i) := by
  rw [port_amp,local_frame _ _ (neighbor_sq p x)]

/-- At the last visit every pair of left and right sites has a CZ.
Its sign depends only on the two parities. -/
theorem clear_complete (l r : S → Bool) :
    ∏ i, ∏ j, (if l i && r j then (-1:ℂ) else 1) =
      (-1:ℂ)^(((∑ i, (l i).toNat) % 2) * ((∑ j, (r j).toNat) % 2)) := by
  have e (u v : Bool) : (if u && v then (-1:ℂ) else 1) = (-1:ℂ)^(u.toNat*v.toNat) := by
    cases u <;> cases v <;> simp
  have mod2 (n : ℕ) : (-1:ℂ)^n = (-1:ℂ)^(n%2) := by
    rcases Nat.even_or_odd n with h|h
    · simp [h.neg_one_pow,Nat.even_iff.mp h]
    · simp [h.neg_one_pow,Nat.odd_iff.mp h]
  simp only [e,prod_pow_eq_pow_sum,← mul_sum,← sum_mul]
  rw [mod2, Nat.mul_mod,← mod2]

end WideOR.Upper.Layers
