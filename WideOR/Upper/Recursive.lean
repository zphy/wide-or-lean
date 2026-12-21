import WideOR.Upper.Node

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {n b r : ℕ}

abbrev Bundle (L : Node b) (r : ℕ) := Fin r → Bool × L.aux
abbrev Work (L : Node b) (R : Node r) := Bundle L r × R.aux

def row (x : Probes n) (i : Fin r) (j : Fin b) : Bool :=
  if p : i.val*b+j.val < n then x ⟨i.val*b+j.val,p⟩ else false

def flags (b r : ℕ) (x : Probes n) : Probes r :=
  fun i => answer (emptyProbes b) (row x i) false

theorem all_clear (pos : 0 < b) (fit : n ≤ r*b) (x : Probes n) :
    flags b r x = emptyProbes r ↔ x = emptyProbes n := by
  constructor
  · intro hx; funext j
    let i := group pos fit j
    let k : Fin b := ⟨j.val % b,Nat.mod_lt _ pos⟩
    have flat : i.val*b+k.val = j.val := by
      change j.val / b*b + j.val % b = j.val
      rw [mul_comm,Nat.div_add_mod]
    have h : row x i = emptyProbes b := by
      by_contra e
      have t := congrFun hx i
      simp [flags,answer,e,emptyProbes] at t
    have t := congrFun h k
    simpa [row,flat,j.isLt,emptyProbes] using t
  · rintro rfl
    have z (i : Fin r) : row (emptyProbes n) i = emptyProbes b := by
      funext j; unfold row; split <;> rfl
    funext i; simp [flags,z,answer,emptyProbes]

def lowerWires (L : Node b) (R : Node r) :
    (Bool × Work L R) ≃ (Bool × R.aux) × Bundle L r where
  toFun | (a,y,t) => ((a,t),y)
  invFun | ((a,t),y) => (a,y,t)
  left_inv _ := rfl
  right_inv _ := rfl

def upperWires (L : Node b) (R : Node r) :
    (Bool × Work L R) ≃ (Fin r → L.aux) × Probes r × Bool × R.aux where
  toFun | (a,y,t) => (fun i => (y i).2,fun i => (y i).1,a,t)
  invFun | (s,f,a,t) => (a,fun i => (f i,s i),t)
  left_inv _ := rfl
  right_inv _ := rfl

def compute (L : Node b) (R : Node r) (x : Probes n) :=
  wire (lowerWires L R) (parallel (fun i => L.gate (row x i)))

def reduce (L : Node b) (R : Node r) :=
  wire (upperWires L R) (branches R.gate)

def storeFlags (L : Node b) (R : Node r) (y : Probes r) : Work L R :=
  (fun i => (y i,L.zero),R.zero)

theorem compute_basis (L : Node b) (R : Node r) (x : Probes n) (a : Bool) :
    compute L R x (ket (a,storeFlags L R (emptyProbes r)) 1) =
      ket (a,storeFlags L R (flags b r x)) 1 := by
  apply wire_basis
  · rfl
  exact parallel_basis (fun i => L.gate (row x i)) (fun _ => (false,L.zero))
    (fun i => (flags b r x i,L.zero)) (fun i => L.column (row x i) false)

theorem reduce_basis (L : Node b) (R : Node r) (y : Probes r) (a : Bool) :
    reduce L R (ket (a,storeFlags L R y) 1) =
      ket (answer (emptyProbes r) y a,storeFlags L R y) 1 := by
  apply wire_basis
  · rfl
  exact branch_basis R.gate y _ _ (R.column y a)

/-- All r small nodes can operate on disjoint registers. Their answers
control a single top node, then the lower nodes run in reverse. -/
def stack (L : Node b) (R : Node r) (pos : 0 < b) (fit : n ≤ r*b) : Node n where
  aux := Work L R
  zero := storeFlags L R (emptyProbes r)
  gate x := sandwich (compute L R x) (reduce L R)
  column := by
    intro x a
    change (compute L R x).symm (reduce L R (compute L R x _)) = _
    apply (compute L R x).injective
    rw [LinearIsometryEquiv.apply_symm_apply,compute_basis,reduce_basis,compute_basis]
    unfold answer
    by_cases e : x = emptyProbes n
    · rw [if_pos ((all_clear pos fit x).mpr e),if_pos e]
    · rw [if_neg (mt (all_clear pos fit x).mp e),if_neg e]
  twice := fun x => sandwich_twice _ _ (wire_twice _ _ (branch_inv _ R.twice))

def groups (n : ℕ) := n / bitsNeeded n + 1

def tree : ℕ → (n : ℕ) → Node n
  | 0,n => leaf n
  | j+1,n => stack (tree j (bitsNeeded n)) (tree j (groups n))
      (Nat.succ_pos _) (by rw [mul_comm]; exact (Nat.lt_mul_div_succ n (Nat.succ_pos _)).le)

end WideOR.Upper
