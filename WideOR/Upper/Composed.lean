import WideOR.Upper.BellOperator

open Finset Filter Real
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {X K A : Type} [Fintype X] [Fintype K] [Fintype A] {k : ℕ}

def withFlag (b : K ≃ (A → Bool)) : (Bool × K) ≃ (Unit ⊕ A → Bool) :=
  joinBits (Equiv.funUnique Unit Bool).symm b

theorem extra (p : Fintype.card A = k) : Fintype.card (Unit ⊕ A) = k+1 := by
  simp [p,add_comm]

def runBell (W : X → Test K) (u : K ≃ (A → Bool)) (p : Fintype.card A = k)
    (F : Finset (Fin k) → Test (Seed 1 k))
    (M : Finset (Fin (k+1)) → Test (Seed 1 (k+1))) :=
  five W (completed 1 k (fun z => F (label p u z)))
    (completed 1 (k+1) (fun z => M (label (extra p) (withFlag u) z)))

set_option maxRecDepth 4000 in
theorem run_bound (W : X → Test K) (zero : X) (o : K)
    (u : K ≃ (A → Bool)) (p : Fintype.card A = k) (uz : u o = fun _ => false)
    (F : Finset (Fin k) → Test (Seed 1 k))
    (M : Finset (Fin (k+1)) → Test (Seed 1 (k+1)))
    (hf : Clean F ∅ (origin 1 k) (blockError 1 k))
    (hm : Clean M ∅ (origin 1 (k+1)) (blockError 1 (k+1)))
    {δ ε : ℝ} (hw : Coherent W zero o δ)
    (sum : 2*blockError 1 k + blockError 1 (k+1) + δ ≤ ε) :
    JointError (runBell W u p F M) zero o (zeros 1 k) (zeros 1 (k+1)) ε := by
  have f := completed_good (reindex_clean (label p u) o (label_zero p u uz) hf)
  have z : withFlag u (false,o) = fun _ => false := join_zero rfl uz
  have m := completed_good (reindex_clean (label (extra p) (withFlag u)) (false,o)
    (label_zero (extra p) _ z) hm)
  intro v hv
  apply le_trans _ sum
  exact assembled W zero o (zeros 1 k) (zeros 1 (k+1))
    (ε := blockError 1 k) (η := blockError 1 (k+1)) (exp_pos _).le (exp_pos _).le
    (completed 1 k (fun r => F (label p u r)))
    (completed 1 (k+1) (fun r => M (label (extra p) (withFlag u) r)))
    (completed_inv 1 k _) f m hw v hv

def BuiltBell (h n : ℕ) (ε : ℝ) :=
  let k := remainder h n
  let q := n / stride h
  let j := n % stride h
  ∃ (t : ℝ) (f : Driver q h → Fin (2*q))
    (F : Finset (Fin k) → Test (Seed 1 k))
    (M : Finset (Fin (k+1)) → Test (Seed 1 (k+1))),
    0 < t ∧ Function.Injective (fun i => (i.2,f i)) ∧
    BuiltBlock 1 k F ∧ BuiltBlock 1 (k+1) M ∧
      JointError (runBell (bellFamily j t f) (unpack q h j) (wires_count h n) F M) ∅
        (idle q h j) (zeros 1 k) (zeros 1 (k+1)) ε

/-- A concrete state-vector theorem. There are no ideal shorter OR calls.
The flag and middle calls both use recursive exact seed oracles. -/
theorem bell_composed (h : ℕ) :
    0 < rate h / 2 ∧ ∀ᶠ n : ℕ in atTop,
      BuiltBell h n (exp (-(rate h / 2 * (log n)^2))) := by
  have grow := grows_remainder h
  have grow' : Tendsto (fun n => remainder h n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) grow
  refine ⟨half_pos (rate_pos h),?_⟩
  filter_upwards [bell_parameters h,grow.eventually (explicit_tests le_rfl),
    grow'.eventually (explicit_tests le_rfl),total_error h] with n param a b err
  obtain ⟨k,t,room,pos,small,loss⟩ := param
  obtain ⟨f,inj,bnd⟩ := bellDesign room pos small
  obtain ⟨F,fw,hf⟩ := a
  obtain ⟨M,mw,hm⟩ := b
  refine ⟨t,f,F,M,pos,inj,fw,mw,
    run_bound _ _ _ _ _ (idle_zero _ _ _) F M hf hm ?_ err⟩
  apply finish _ _ _ _ loss (bell_empty _ _ _)
  · intro D ne
    rw [bellFamily,idle,spare_return,bell_operator_return]
    exact bnd D (nonempty_iff_ne_empty.mpr ne)
  · positivity

end WideOR.Upper
