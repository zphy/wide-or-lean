import WideOR.Upper.Seeds

noncomputable section
open Finset Real
open scoped Classical
namespace WideOR.Upper

variable {A K : Type} [Fintype A] [DecidableEq A] [Fintype K]

/-- A parallel Hadamard layer in a specified ordering of the bits. -/
def spread (e : K ≃ (A → Bool)) : Test K :=
  ((pull e.symm).trans (walsh A)).trans (pull e)

theorem spread_zero (e : K ≃ (A → Bool)) (o : K) (z : e o = fun _ => false) (i : K) :
    spread e (ket o 1) i = (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card A := by
  change walsh A (pull e.symm (ket o 1)) (e i) = _
  have h : pull e.symm (ket o 1) = ket (fun _ => false) 1 := by
    apply PiLp.ext; intro j
    rw [← z,pull_apply,ket_apply,ket_apply,Equiv.symm_apply_eq]
  rw [h,walsh_apply]
  simp only [ket_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  exact (uniform_column (e i)).2

theorem spread_mean (e : K ≃ (A → Bool)) (o : K) (z : e o = fun _ => false)
    (φ : K → ℂ) (p : ∀ i, ‖φ i‖ = 1) :
    ret (sandwich (spread e) (kick (Equiv.refl _) φ p)) o = mean φ := by
  change (spread e).symm (kick _ φ p (spread e (ket o 1))) o = _
  rw [← entry_inner,← (spread e).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
    PiLp.inner_apply,mean,div_eq_mul_inv,sum_mul]
  have card : Fintype.card K = 2^Fintype.card A := by
    rw [Fintype.card_congr e]; simp
  rw [card]
  apply sum_congr rfl; intro i _
  have q : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [RCLike.inner_apply]
  change φ i * spread e (ket o 1) i * _ = _
  rw [spread_zero e o z,map_pow,map_inv₀,Complex.conj_ofReal,mul_assoc,← sq,
    ← pow_mul,mul_comm (Fintype.card A),pow_mul,inv_pow,q,inv_pow]
  push_cast
  rfl

variable {n b m : ℕ}

def blockDiagonal (b : ℕ) (d : Fin (2*m) → ℕ) (w : Fin m → ℕ)
    (v : PhaseSeed (Fin (2*m)) (Fin m)) : ℂ :=
  checkPhase d v.1.1 * ∏ j, if v.1.2 j then cis (π*w j/b) else 1

theorem diagonal_unit (b : ℕ) (d : Fin (2*m) → ℕ) (w : Fin m → ℕ)
    (v : PhaseSeed (Fin (2*m)) (Fin m)) : ‖blockDiagonal b d w v‖ = 1 := by
  rw [blockDiagonal,norm_mul,checkUnit,one_mul,norm_prod]
  exact prod_eq_one fun i _ => by split <;> simp

def blockUnitary (b : ℕ) (d : Fin (2*m) → ℕ) (w : Fin m → ℕ) :=
  sandwich (spread (seedOrder m))
    (kick (Equiv.refl _) (blockDiagonal b d w) (diagonal_unit b d w))

theorem diagonal_return (b : ℕ) (d : Fin (2*m) → ℕ) (w : Fin m → ℕ) :
    ret (blockUnitary b d w) (pzero _ _) = phaseReturn b d w := by
  rw [blockUnitary,spread_mean _ _ (order_zero m)]
  unfold mean blockDiagonal phaseReturn parity block avg checkPhase
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [div_mul_div_comm]
  simp [sum_mul_sum]
  have univ_eq {I : Type} (t u : Fintype I) : @univ I t = @univ I u :=
    congrArg (fun f => @univ I f) (Subsingleton.elim _ _)
  congr 1
  · exact univ_eq _ _
  funext i
  congr 1
  exact univ_eq _ _

def blockFamily (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m))
    (D : Finset (Fin n)) := blockUnitary b (checks f D) (weight hb fit D)

theorem block_empty (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m)) :
    blockFamily hb fit f ∅ = LinearIsometryEquiv.refl ℂ _ := by
  have h : kick (Equiv.refl _) (blockDiagonal b (checks f ∅) (weight hb fit ∅))
      (diagonal_unit _ _ _) = LinearIsometryEquiv.refl ℂ _ := by
    apply LinearIsometryEquiv.ext; intro v
    apply PiLp.ext; intro i
    change blockDiagonal b _ _ i * v i = v i
    simp [blockDiagonal,checkPhase,checks,Graph.dr,Graph.edges,weight]
  unfold blockFamily blockUnitary
  rw [h]
  apply LinearIsometryEquiv.ext; intro v
  exact LinearIsometryEquiv.symm_apply_apply _ _

end WideOR.Upper
