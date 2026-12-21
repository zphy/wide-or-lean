import WideOR.Upper.Phase
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Real
open scoped Classical
noncomputable section
namespace WideOR.Upper

/-- Each step flips the basis bit if x is set. z controls the Pauli sign.
The global i of a Y is immaterial for trace magnitudes. -/
structure Spin where
  x : Bool
  z : Bool
  angle : ℝ
  scalar : ℂ
  unit : ‖scalar‖ = 1

namespace Spin

def amp (u : Spin) (b : Bool) :=
  u.scalar * (if u.z && b then -1 else 1) * cis (if b then -u.angle else u.angle)

def thenOp (u v : Spin) : Spin where
  x := u.x ^^ v.x
  z := u.z ^^ v.z
  angle := u.angle + (if u.x then -v.angle else v.angle)
  scalar := u.scalar * v.scalar * (if v.z && u.x then -1 else 1)
  unit := by split <;> simp [u.unit,v.unit]

theorem compose (u v : Spin) (b : Bool) :
    (u.thenOp v).amp b = u.amp b * v.amp (b ^^ u.x) := by
  cases u with | mk x z t a ha =>
    cases v with | mk y w s c hc =>
      cases x <;> cases z <;> cases w <;> cases b <;>
        simp [amp,thenOp,cis_add] <;> ring

def identity : Spin := ⟨false,false,0,1,norm_one⟩

/-- Diagonal matrix element of a monomial qubit operator. -/
def diag (u : Spin) (b : Bool) := if u.x then 0 else u.amp b

def tr (u : Spin) : ℂ := (u.diag true + u.diag false) / 2

theorem norm_tr (u : Spin) : ‖u.tr‖ =
    if u.x then 0 else if u.z then |sin u.angle| else |cos u.angle| := by
  have e (t : ℝ) : cis t = (cos t : ℂ) + (sin t : ℂ) * Complex.I := by
    rw [cis, Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  cases u with | mk x z t a ha =>
    cases x
    · cases z
      · have h : (a * cis (-t) + a * cis t) / 2 = a * (cos t : ℂ) := by
          rw [e,e,cos_neg,sin_neg,Complex.ofReal_neg]; ring
        simp [tr,diag,amp,h,ha, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · have h : (-(a * cis (-t)) + a * cis t) / 2 =
            a * (sin t : ℂ) * Complex.I := by
          rw [e,e,cos_neg,sin_neg,Complex.ofReal_neg]; ring
        simp [tr,diag,amp,h,ha, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · simp [tr,diag]

theorem tr_le (u : Spin) : ‖u.tr‖ ≤ 1 := by
  rw [norm_tr]
  split_ifs
  · norm_num
  · exact abs_sin_le_one _
  · exact abs_cos_le_one _

theorem tr_perturb (u : Spin) (h : |u.angle| ≤ 1/4) :
    ‖u.tr‖ ≤ exp (-(u.angle^2/2)) := by
  rw [norm_tr]
  have hi : |u.angle| ≤ π/2 := by linarith [pi_gt_three]
  have lo := cos_nonneg_of_mem_Icc (show u.angle ∈ Set.Icc (-(π/2)) (π/2) from abs_le.mp hi)
  have upper := cos_gaussian _ (abs_nonneg _) hi
  rw [cos_abs,sq_abs] at upper
  split_ifs
  · exact (exp_pos _).le
  · apply le_trans abs_sin_le_abs
    apply le_trans _ upper
    have v := one_sub_sq_div_two_le_cos (x := u.angle)
    have t := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at t
    linarith
  · rwa [abs_of_nonneg lo]

end Spin

/-- Largest signed binary summand dominates all smaller ones combined. -/
theorem signed_powers (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ S, |f i| = 2^i) {p : ℕ} (hs : S ⊆ range p) :
    |∑ i ∈ S, f i| ≤ 2^p - 1 ∧ (S.Nonempty → 1 ≤ |∑ i ∈ S, f i|) := by
  have top (T : Finset ℕ) (n : ℕ) (sub : T ⊆ S) (fit : T ⊆ range n) :
      |∑ i ∈ T, f i| ≤ 2^n - 1 := by
    calc
      _ ≤ ∑ i ∈ T, |f i| := abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ T, (2:ℝ)^i := sum_congr rfl (fun i hi => hf i (sub hi))
      _ ≤ ∑ i ∈ range n, (2:ℝ)^i := sum_le_sum_of_subset_of_nonneg fit (by intros; positivity)
      _ = _ := by simpa [show (2:ℝ)-1=1 by norm_num] using geom_sum_mul (2:ℝ) n
  refine ⟨top S p (Subset.refl _) hs, ?_⟩
  intro ne
  let m := S.max' ne
  have hm : m ∈ S := max'_mem S ne
  have fit : S.erase m ⊆ range m := by
    intro i hi
    obtain ⟨dif,mem⟩ := mem_erase.mp hi
    exact mem_range.mpr (lt_of_le_of_ne (le_max' S i mem) dif)
  have a := top _ _ (erase_subset m S) fit
  have b := abs_sub (∑ i ∈ S, f i) (∑ i ∈ S.erase m, f i)
  rw [← sum_erase_add _ f hm, add_sub_cancel_left, hf m hm] at b
  rw [← sum_erase_add _ f hm]
  linarith

/-- Binary labels are indexed from the least significant bit. A list of
factors may use any order of significance. -/
def word : List Spin → Spin
  | [] => Spin.identity
  | u :: us => u.thenOp (word us)

theorem word_amp (u : Spin) (us : List Spin) (b : Bool) :
    (word (u::us)).amp b = u.amp b * (word us).amp (b ^^ u.x) := Spin.compose _ _ _

/-- The signs depend on all earlier flips. Distinct exponents are enough. -/
theorem word_angle (us : List Spin) (scale : ℝ) (hscale : 0 < scale) {p : ℕ}
    (labels : List ℕ) (distinct : labels.Nodup)
    (matchAngles : List.Forall₂ (fun u j => j < p ∧ |u.angle| = scale * 2^j) us labels) :
    |(word us).angle| ≤ scale * 2^p ∧ (us ≠ [] → scale ≤ |(word us).angle|) := by
  have aux (v : List Spin) (js : List ℕ) (uniq : js.Nodup)
      (h : List.Forall₂ (fun u j => j < p ∧ |u.angle| = scale * 2^j) v js) :
      ∃ f : ℕ → ℝ, (word v).angle = scale * ∑ i ∈ js.toFinset, f i ∧
        (∀ i ∈ js.toFinset, |f i| = 2^i) ∧ js.toFinset ⊆ range p := by
    induction h with
    | nil => exact ⟨fun _ => 0, by simp [word,Spin.identity], by simp, by simp⟩
    | @cons u j us js e _ ih =>
      obtain ⟨fresh, uniq'⟩ := List.nodup_cons.mp uniq
      obtain ⟨f, eq, absf, fit⟩ := ih uniq'
      let g := fun i => if i = j then u.angle / scale else if u.x then -f i else f i
      have tail (i : ℕ) (hi : i ∈ js.toFinset) : g i = if u.x then -f i else f i :=
        if_neg (fun a => fresh (List.mem_toFinset.mp (a ▸ hi)))
      refine ⟨g, ?_, ?_, ?_⟩
      · rw [List.toFinset_cons, sum_insert (by simpa using fresh), sum_congr rfl tail]
        change u.angle + (if u.x then -(word us).angle else (word us).angle) = _
        rw [eq]
        have gj : g j = u.angle / scale := if_pos rfl
        rw [gj]
        cases u.x <;> simp [sum_neg_distrib] <;> field_simp
      · intro i hi
        rw [List.toFinset_cons] at hi
        rcases mem_insert.mp hi with rfl | h
        · simp [g,abs_div,abs_of_pos hscale,e.2,mul_div_cancel_left₀ _ hscale.ne']
        · rw [tail i h]; split <;> simp [absf i h]
      · rw [List.toFinset_cons]; exact insert_subset (mem_range.mpr e.1) fit
  obtain ⟨f,eq,a,s⟩ := aux us labels distinct matchAngles
  obtain ⟨hi,lo⟩ := signed_powers _ f a s
  rw [eq,abs_mul,abs_of_pos hscale]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hscale.le, fun ne => ?_⟩
  have mem : labels.toFinset.Nonempty := by
    cases matchAngles with
    | nil => contradiction
    | cons => simp
  exact le_mul_of_one_le_right hscale.le (lo mem)

end WideOR.Upper
