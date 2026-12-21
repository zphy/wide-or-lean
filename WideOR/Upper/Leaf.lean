import WideOR.Upper.FanLayers

noncomputable section
open Finset Real
open scoped Classical
namespace WideOR.Upper.Layers

/-- Two single-wire phases in parallel, then CNOT, negative phase,
CNOT. The phase angle on each single wire is π/2^j. -/
def pairPhase (j : ℕ) (a b : Bool) :=
  cis (π/2^j * bit a) * cis (π/2^j * bit b) * cis (-(π/2^j) * bit (a ^^ b))

theorem pair_action (j : ℕ) (a b : Bool) :
    ((a ^^ b) ^^ b) = a ∧
    pairPhase j a b = cis (2*π/2^j * bit a * bit b) := by
  refine ⟨by simp,?_⟩
  rw [pairPhase,← cis_add,← cis_add]
  congr 1
  cases a <;> cases b <;> simp [bit]
  ring

variable {n m : ℕ}

/-- One pair of copies per input-probe interaction. -/
theorem weight_pairs (D : Finset (Fin n)) (y : Probes m) :
    (∏ j : Fin m, ∏ i : Fin n, pairPhase (j.val+1) (decide (i ∈ D)) (y j)) =
      weightPhase m D.card y := by
  apply prod_congr rfl
  intro j _
  have e (i : Fin n) : pairPhase (j.val+1) (decide (i ∈ D)) (y j) =
      if i ∈ D then cis (π/2^j.val * bit (y j)) else 1 := by
    rw [(pair_action _ _ _).2]
    by_cases hi : i ∈ D <;> simp [hi,bit,pow_succ]
    congr 1
    ring
  simp only [e,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,cis_times]
  cases y j <;> simp [bit]
  congr 1
  ring

def parityBit (y z : Probes m) := decide (xorValue y z = 1)

theorem parity_value (y z : Probes m) :
    (parityBit y z).toNat = xorValue y z := by
  unfold parityBit xorValue
  have t : countMask y z % 2 = 0 ∨ countMask y z % 2 = 1 := by omega
  rcases t with h|h <;> simp [h]

/-- One copy of the answer for each subset, including the empty set. -/
theorem mask_pairs (y : Probes m) (a : Bool) :
    (∏ z : Probes m, pairPhase m a (parityBit y z)) =
      if a then maskPhase y else 1 := by
  cases a
  · simp [(pair_action _ _ _).2,bit]
  · change _ = maskPhase y
    unfold maskPhase
    rw [Fintype.card_fin]
    apply prod_congr rfl; intro z _
    rw [(pair_action _ _ _).2]
    simp [bit,parity_value]
    congr 1; ring

/-- Hadamard-conjugated fanout, restricted to the targets selected by z.
This entry identity expresses F H = H P, where P writes the subset XOR
into an arbitrary target a. -/
theorem parity_fan (y z u : Probes m) (a b : Bool) :
    hentry b a * walshEntry (fun i => u i ^^ (b && z i)) y =
    hentry b (a ^^ parityBit y z) * walshEntry u y := by
  have sign (i : Fin m) :
      hentry (u i ^^ z i) (y i) =
        hentry (u i) (y i) * (if z i then (-1:ℂ)^(y i).toNat else 1) := by
    rw [hsign]; cases z i <;> cases y i <;> simp
  cases b
  · simp [hentry]
  · unfold walshEntry
    simp only [Bool.true_and,sign,prod_mul_distrib,parity_sign]
    have v : (xorValue y z : ℂ) = ((parityBit y z).toNat : ℂ) := by rw [parity_value]
    rw [v]
    cases a <;> cases parityBit y z <;> simp [hentry] <;> ring

/-- Compression uses two copy banks of n*m qubits. Fans cost one
control plus all their targets. Each pair costs 3 rotations and 2 CNOTs. -/
def compressLayers (n m : ℕ) : List ℕ :=
  let c := n*m
  let f := n+m+2*c
  [m,f,2*c,2*c,c,2*c,f,m]

/-- Use a rectangular m-by-t bank of copies for all t masks. A mask
ignores its unused copies. Charge all m+1 wires for each parity layer.
The answer H and fans overlap with the parity layers. -/
def subsetLayers (m t : ℕ) : List ℕ :=
  let f := m + m*t
  let r := (m+1)*t
  [f,r+1,r+(t+1),r,2*t,2*t,t,2*t,r,r+(t+1),r+1,f]

def leafLayers (n : ℕ) :=
  let m := bitsNeeded n
  let c := compressLayers n m
  c ++ subsetLayers m (2^m) ++ c.reverse

def copySpace (n : ℕ) :=
  let m := bitsNeeded n
  m + 2*n*m + (m+2)*2^m

theorem leaf_budget (hn : 1 ≤ n) :
    (leafLayers n).length = 28 ∧ (leafLayers n).sum ≤ 100*n*bitsNeeded n ∧
      copySpace n ≤ 100*n*bitsNeeded n := by
  let m := bitsNeeded n
  have hm : 1 ≤ m := Nat.succ_pos _
  have ht : 2^m ≤ n*2 := by
    unfold m bitsNeeded
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.ne_of_gt hn))
  have u := Nat.mul_le_mul_left m ht
  have w : n ≤ n*m := Nat.le_mul_of_pos_right _ hm
  have v : m ≤ n*m := Nat.le_mul_of_pos_left _ hn
  refine ⟨rfl,?_⟩
  simp only [leafLayers,compressLayers,subsetLayers,copySpace,List.sum_append,
    List.sum_reverse,List.sum_cons,List.sum_nil]
  dsimp [m] at *
  constructor <;> nlinarith

end WideOR.Upper.Layers
