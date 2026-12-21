import WideOR.Upper.Parameters
import WideOR.Upper.Fourier

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper

abbrev Probes (m : ℕ) := Fin m → Bool
def emptyProbes (m : ℕ) : Probes m := fun _ => false

theorem phase_unit (m w : ℕ) (y : Probes m) : ‖weightPhase m w y‖ = 1 := by
  rw [weightPhase,norm_prod]
  exact prod_eq_one fun i _ => by split <;> simp

def compress (m w : ℕ) : Test (Probes m) :=
  sandwich (walsh (Fin m)) (kick (Equiv.refl _) (weightPhase m w) (phase_unit m w))

theorem compress_zero (m : ℕ) : compress m 0 = LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext; intro v
  have id : kick (Equiv.refl _) (weightPhase m 0) (phase_unit m 0) (walsh _ v) = walsh _ v := by
    apply PiLp.ext; intro i
    change weightPhase m 0 i * walsh _ v i = _
    simp [weightPhase]
  exact (congrArg (walsh _).symm id).trans (LinearIsometryEquiv.symm_apply_apply _ _)

theorem compress_return (m w : ℕ) :
    ret (compress m w) (emptyProbes m) = mean (weightPhase m w) := by
  let c := ((Real.sqrt 2 : ℂ)⁻¹) ^ m
  have init (y : Probes m) : walsh (Fin m) (ket (emptyProbes m) 1) y = c := by
    rw [walsh_apply]
    simp
    unfold emptyProbes
    rw [(uniform_column y).2,Fintype.card_fin]
  have sq : c*c = ((2:ℂ)^m)⁻¹ := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [← sq]
    unfold c
    rw [← pow_mul,mul_comm,pow_mul,inv_pow,h,inv_pow]
  change (∑ y, walshEntry (emptyProbes m) y *
    (weightPhase m w y * walsh (Fin m) (ket (emptyProbes m) 1) y)) = _
  rw [mean,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl; intro y _
  have e : walshEntry (emptyProbes m) y = c := by
    unfold emptyProbes
    rw [(uniform_column y).1,Fintype.card_fin]
  rw [init,e,mul_left_comm,sq]
  simp

variable {D : Type} [Fintype D] {m : ℕ}

def compressedOR (m : ℕ) (weight : D → ℕ) : Test (D × Bool × Probes m) :=
  branches fun d => sandwich (withSpare Bool (compress m (weight d))) (subsetOR (Fin m))

theorem compressed_exact (weight : D → ℕ) (zero : D)
    (hz : weight zero = 0) (pos : ∀ d, d ≠ zero → 0 < weight d)
    (size : ∀ d, weight d < 2^m) :
    Accurate (compressedOR m weight) zero (emptyProbes m) 0 := by
  have id0 : compress m (weight zero) = LinearIsometryEquiv.refl ℂ _ := by
    rw [hz,compress_zero]
  have ret0 (d : D) (ne : d ≠ zero) :
      ‖ret (compress m (weight d)) (emptyProbes m)‖ ≤ 0 := by
    rw [compress_return,exact_compression (pos d ne) (size d),norm_zero]
  have h := finish (fun d => compress m (weight d)) zero (emptyProbes m)
    le_rfl (by norm_num : (2:ℝ)*0 ≤ 0) id0 ret0
  unfold compressedOR
  rw [subset_correct]
  exact clean_block (clean_of_coherent _ _ _ h)

def exactSeed (k : ℕ) := compressedOR (bitsNeeded k) (fun d : Finset (Fin k) => d.card)

theorem seed_correct (k : ℕ) : Accurate (exactSeed k) ∅ (emptyProbes (bitsNeeded k)) 0 := by
  apply compressed_exact _ _ card_empty
  · exact fun d ne => card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  · intro d
    have b : d.card ≤ k := by simpa using card_le_univ d
    exact b.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)

end WideOR.Upper
