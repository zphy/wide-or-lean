import WideOR.Upper.Recursive

noncomputable section
open Real Filter
namespace WideOR.Upper

/-- The actual number of auxiliary bits carried by the denotation,
including the block answers. Native temporary copies are separate. -/
def auxBits : ℕ → ℕ → ℕ
  | 0,n => bitsNeeded n
  | j+1,n => groups n * (1 + auxBits j (bitsNeeded n)) + auxBits j (groups n)

theorem aux_card (j n : ℕ) :
    Fintype.card (tree j n).aux = 2 ^ auxBits j n := by
  induction j generalizing n with
  | zero =>
    change Fintype.card (Probes (bitsNeeded n)) = _
    simp [Probes,auxBits]
  | succ j ih =>
    change Fintype.card (Work (tree j (bitsNeeded n)) (tree j (groups n))) = _
    simp only [Work,Bundle,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,ih,auxBits]
    rw [pow_add,Nat.mul_comm (groups n),pow_mul,pow_add,pow_one]

/-- Numerical size recurrence for any per-leaf budget B n log₂(n+1),
rounded up to the integer bit length. No gates are counted implicitly. -/
def charges (B : ℕ) : ℕ → ℕ → ℕ
  | 0,n => B * n * bitsNeeded n
  | j+1,n => 2 * groups n * charges B j (bitsNeeded n) + charges B j (groups n)

def layers : ℕ → ℕ
  | 0 => 28
  | j+1 => 3 * layers j

theorem group_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ bitsNeeded n ∧ 2 ≤ groups n ∧ groups n ≤ n ∧ groups n * bitsNeeded n ≤ 2*n := by
  have b : 2 ≤ bitsNeeded n := (show 2 ≤ bitsNeeded 2 by decide).trans (bits_mono hn)
  have c := bits_le (show 1 ≤ n by omega)
  have d : 1 ≤ n / bitsNeeded n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using c)
  have f : groups n * bitsNeeded n ≤ 2*n := by
    unfold groups
    rw [add_mul,one_mul]; have := Nat.div_mul_le_self n (bitsNeeded n); omega
  exact ⟨b,Nat.add_le_add_right d 1,by nlinarith,f⟩

theorem aux_le {B n : ℕ} (hb : 1 ≤ B) (hn : 2 ≤ n) (j : ℕ) :
    1 ≤ auxBits j n ∧ auxBits j n ≤ charges B j n := by
  induction j generalizing n with
  | zero =>
    rw [auxBits,charges]
    exact ⟨Nat.succ_pos _,Nat.le_mul_of_pos_left _ (by positivity)⟩
  | succ j ih =>
    obtain ⟨l,r,_⟩ := group_bounds hn
    have u := ih l
    have v := ih r
    rw [auxBits,charges]
    refine ⟨by omega, Nat.add_le_add ?_ v.2⟩
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem estimate (B j n : ℕ) (hn : 2 ≤ n) :
    charges B j n ≤ (6^j*B) * n * iterBits (j+1) n := by
  induction j generalizing n with
  | zero => simp [charges,iterBits]
  | succ j ih =>
    obtain ⟨l,r,le,fit⟩ := group_bounds hn
    let C := 6^j*B
    let t := iterBits (j+1+1) n
    have pt : 1 ≤ t := (iter_small _ (by omega : 1 ≤ n)).1
    have low : charges B j (bitsNeeded n) ≤ C * bitsNeeded n * t := by
      have h := ih _ l; rw [iter_step] at h; exact h
    have up : charges B j (groups n) ≤ C * groups n * bitsNeeded n := by
      have h := (iter_mono (j+1) le).trans (bits_mono (iter_small j (by omega : 1 ≤ n)).2)
      exact (ih _ r).trans (Nat.mul_le_mul_left _ h)
    rw [charges,pow_succ]
    calc
      _ ≤ 2*groups n*(C*bitsNeeded n*t) + C*groups n*bitsNeeded n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ low) up
      _ = C * (groups n * bitsNeeded n) * (2*t+1) := by ring
      _ ≤ C * (2*n) * (3*t) := Nat.mul_le_mul (Nat.mul_le_mul_left _ fit) (by omega)
      _ = _ := by unfold C t; ring

end WideOR.Upper
