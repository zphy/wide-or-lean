import WideOR.Upper.Phase
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

abbrev Vec (K : Type) := EuclideanSpace ℂ K
abbrev Test (K : Type) [Fintype K] := Vec K ≃ₗᵢ[ℂ] Vec K

variable {K X : Type} [Fintype K] [Fintype X]

def ket (o : K) (a : ℂ) : Vec K := EuclideanSpace.single o a

omit [Fintype K] in
@[simp] theorem ket_apply (o : K) (a : ℂ) (i : K) :
    ket o a i = if i = o then a else 0 := by simp [ket]

omit [Fintype K] in
theorem ket_eq (o : K) (a : ℂ) : ket o a = a • ket o 1 := by
  apply PiLp.ext
  intro j
  by_cases e : j = o <;> simp [e]

def ret (W : Test K) (o : K) := W (ket o 1) o

/-- One sector of the state after the ideal flag and test. For the
flag-zero sector only the all-zero borrowed input contributes. -/
def prepare (W : Test K) (o : K) (v : Bool → Vec K) (f a : Bool) :=
  W (if f then v a - ket o (v a o) else ket o (v a o))

/-- Middle OR on flag and tested register, viewed before uncomputation. -/
def middle (W : Test K) (o : K) (v : Bool → Vec K) (f a : Bool) : Vec K :=
  WithLp.toLp 2 fun i => if f = false ∧ i = o then prepare W o v f a i
    else prepare W o v f (!a) i

def expected (W : Test K) (o : K) (v : Bool → Vec K) (nz f a : Bool) :=
  prepare W o v f (if nz || f then !a else a)

theorem goodFlag (W : Test K) (o : K) (v : Bool → Vec K) (nz a : Bool) :
    middle W o v true a = expected W o v nz true a := by
  apply PiLp.ext
  intro i
  simp [middle, expected]

theorem zeroDriver (W : Test K) (o : K) (v : Bool → Vec K) (a : Bool)
    (exact0 : W (ket o 1) = ket o 1) :
    middle W o v false a = expected W o v false false a := by
  have eq (b : Bool) : W (ket o (v b o)) = ket o (v b o) := by
    rw [ket_eq o (v b o), map_smul,exact0]
  apply PiLp.ext
  intro i
  by_cases e : i = o <;> simp [middle,expected,prepare,eq,e]

theorem collision (W : Test K) (o : K) (v : Bool → Vec K) (a : Bool) :
    middle W o v false a - expected W o v true false a =
    ket o ((v a o - v (!a) o) * ret W o) := by
  have e (b : Bool) : W (ket o (v b o)) o = v b o * ret W o := by
    rw [ket_eq, map_smul, PiLp.smul_apply]; rfl
  apply PiLp.ext
  intro i
  by_cases h : i = o <;> simp [middle,expected,prepare,h,e,sub_mul]

theorem entry_le (v : Vec K) (o : K) : ‖v o‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ o)

/-- Arbitrary coherent superpositions of drivers, borrowed bits and answer.
The final reversal preserves this distance. Clean seeds are the special
case where v is supported at o. -/
theorem coherentTest (W : X → Test K) (o : K) (zero : X)
    (v : X → Bool → Vec K) (unit : ∑ x, ∑ a, ‖v x a‖^2 = 1)
    (exact0 : W zero (ket o 1) = ket o 1)
    {β : ℝ} (nonneg : 0 ≤ β) (bias : ∀ x, x ≠ zero → ‖ret (W x) o‖ ≤ β) :
    Real.sqrt (∑ x, ∑ f : Bool, ∑ a : Bool,
      ‖middle (W x) o (v x) f a - expected (W x) o (v x) (decide (x ≠ zero)) f a‖^2)
        ≤ 2 * β := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    _ ≤ ∑ x, (2 * β)^2 * (∑ a, ‖v x a‖^2) := by
      apply sum_le_sum
      intro x _
      rw [Fintype.sum_bool]
      simp only [goodFlag (W x) o (v x) (decide (x ≠ zero)), sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add]
      by_cases h : x = zero
      · subst x
        simp [zeroDriver (W zero) o (v zero) _ exact0]
        positivity
      · simp only [decide_eq_true h, collision, Fintype.sum_bool, Bool.not_true,
          Bool.not_false, ket, PiLp.norm_single, norm_mul]
        have bound (a : Bool) : ‖v x a o - v x (!a) o‖ ^ 2 ≤
            2 * (‖v x true‖ ^ 2 + ‖v x false‖ ^ 2) := by
          have t := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v x a o) (v x (!a) o)) 2
          have u := entry_le (v x true) o
          have w := entry_le (v x false) o
          cases a <;> simp only [Bool.not_false, Bool.not_true] at t ⊢ <;>
            nlinarith [sq_nonneg (‖v x true o‖ - ‖v x false o‖)]
        have m (a : Bool) := mul_le_mul (bound a)
          (pow_le_pow_left₀ (norm_nonneg _) (bias x h) 2) (sq_nonneg _) (by positivity)
        have e := add_le_add (m true) (m false)
        simp only [Bool.not_false, Bool.not_true] at e
        simp only [mul_pow]
        linarith
    _ = _ := by rw [← mul_sum, unit, mul_one]

/-- Three replacements evaluated on ideal prefixes. The intervening exact
unitaries can be absorbed into the maps. -/
theorem hybrid {V : Type} [NormedAddCommGroup V] (v target : V)
    (A B C a b c : V → V) (iB : Isometry B) (iC : Isometry C)
    {ε η δ : ℝ} (ha : dist (A v) (a v) ≤ ε)
    (hb : dist (B (a v)) (b (a v)) ≤ η)
    (hc : dist (C (b (a v))) (c (b (a v))) ≤ ε)
    (ideal : dist (c (b (a v))) target ≤ δ) :
    dist (C (B (A v))) target ≤ 2*ε + η + δ := by
  have u := dist_triangle (B (A v)) (B (a v)) (b (a v))
  rw [iB.dist_eq] at u
  have w := dist_triangle (C (B (A v))) (C (b (a v))) target
  rw [iC.dist_eq] at w
  linarith [dist_triangle (C (b (a v))) (c (b (a v))) target]

end WideOR.Upper
