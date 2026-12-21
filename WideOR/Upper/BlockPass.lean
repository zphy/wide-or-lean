import WideOR.Upper.Cancellation

noncomputable section
open Finset
open scoped Classical
namespace WideOR.Upper.Layers

abbrev PairSeed (m : ℕ) := PhaseSeed (Fin (2*m)) (Fin m)
abbrev Data (n : ℕ) := Finset (Fin n)
abbrev Frame (n m : ℕ) (T : Type) := Data n × Bool × T × PairSeed m

variable {n b m r : ℕ} {T : Type} [Fintype T]

def flipData (a : Fin n → Fin r) (z : PairSeed m → Probes r) :
    Equiv.Perm (Frame n m T) :=
  let g : Frame n m T → Frame n m T :=
    fun ⟨d,c,t,p⟩ => (ones (fire a (z p) (ones.symm d)),c,t,p)
  Function.Involutive.toPerm g (by
    rintro ⟨d,c,t,p⟩; simp [g,twice a (z p) (ones.symm d)])

def fan (a : Fin n → Fin r) (z : PairSeed m → Probes r) : Test (Frame n m T) :=
  pull (flipData a z)

theorem fan_apply (a : Fin n → Fin r) (z : PairSeed m → Probes r)
    (v : Vec (Frame n m T)) (x : Probes n) (c : Bool) (t : T) (p : PairSeed m) :
    fan a z v (ones x,c,t,p) = v (ones (fire a (z p) x),c,t,p) := by
  change v (ones (fire a (z p) (ones.symm (ones x))),c,t,p) = _
  rw [Equiv.symm_apply_apply]

def rotate (b : ℕ) (a : Fin n → Fin m) : Test (Frame n m T) :=
  kick (Equiv.refl _) (fun ⟨d,_,_,p⟩ => rotations b a p.1.2 (ones.symm d)) (by
    rintro ⟨d,c,t,p⟩; simp [rotations,norm_prod])

def weightPass (b : ℕ) (a : Fin n → Fin m) : Test (Frame n m T) :=
  let F : Test (Frame n m T) := fan a (fun p => p.1.2)
  (F.trans (rotate b a)).trans F

theorem weight_apply (a : Fin n → Fin m) (v : Vec (Frame n m T))
    (x : Probes n) (c : Bool) (t : T) (p : PairSeed m) :
    weightPass b a v (ones x,c,t,p) =
      rotations b a p.1.2 (fire a p.1.2 x) * v (ones x,c,t,p) := by
  rw [weightPass,LinearIsometryEquiv.trans_apply,fan_apply,LinearIsometryEquiv.trans_apply]
  change rotations b a p.1.2 (ones.symm (ones (fire a p.1.2 x))) *
    fan a (fun p => p.1.2) v (ones (fire a p.1.2 x),c,t,p) = _
  rw [Equiv.symm_apply_apply,fan_apply,twice a p.1.2 x]

def dataH : Test (Frame n m T) :=
  wire (Equiv.prodComm _ _) (spread ones.symm)

theorem dataH_apply (v : Vec (Frame n m T)) (x : Probes n) (c : Bool) (t : T) (p : PairSeed m) :
    dataH v (ones x,c,t,p) = ∑ u, walshEntry x u * v (ones u,c,t,p) := by
  change walsh (Fin n) (WithLp.toLp 2 fun u => v (ones u,c,t,p)) (ones.symm (ones x)) = _
  rw [Equiv.symm_apply_apply,walsh_apply]

def parityPass (f : Slots n → Fin (2*m)) : Test (Frame n m T) :=
  let F := fun i => (fan (rowMap f i) (fun p => p.1.1) : Test (Frame n m T))
  ((F 0).trans (F 1)).trans (F 2)

theorem parity_apply (f : Slots n → Fin (2*m)) (v : Vec (Frame n m T))
    (x : Probes n) (c : Bool) (t : T) (p : PairSeed m) :
    parityPass f v (ones x,c,t,p) = v (ones (three f p.1.1 x),c,t,p) := by
  simp only [parityPass,LinearIsometryEquiv.trans_apply,fan_apply,three]

def innerPass (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m)) :
    Test (Frame n m T) :=
  ((weightPass b (group hb fit)).trans dataH).trans (parityPass f)

def diagonal (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m)) (d : Data n) :=
  kick (Equiv.refl _) (blockDiagonal b (checks f d) (weight hb fit d)) (diagonal_unit _ _ _)

theorem component_sum {I K : Type} (D : Finset I) (v : I → Vec K) (k : K) :
    (∑ i ∈ D, v i) k = ∑ i ∈ D, v i k := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,sum_insert h,PiLp.add_apply,ih]

theorem mixing (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m))
    (inj : Function.Injective (fun j => (j.1,f j))) :
    Related ones (fun d x => walshEntry (ones.symm d) x * residual b x)
      (innerPass (T := T) hb fit f) (preTest (diagonal hb fit f)) := by
  intro v d
  obtain ⟨u,rfl⟩ := ones.surjective d
  apply PiLp.ext; rintro ⟨c,t,⟨⟨y,z⟩,⟨⟩⟩⟩
  let p : PairSeed m := ((y,z),())
  change innerPass hb fit f v (ones u,c,t,p) = _
  rw [innerPass,LinearIsometryEquiv.trans_apply,parity_apply,
    LinearIsometryEquiv.trans_apply,dataH_apply,component_sum]
  apply sum_congr rfl; intro x _
  rw [weight_apply]
  simp only [Equiv.symm_apply_apply]
  change walshEntry (three f y u) x * (rotations b (group hb fit) z
    (fire (group hb fit) z x) * v (ones x,c,t,p)) =
      walshEntry u x * residual b x * (blockDiagonal b (checks f (ones x))
        (weight hb fit (ones x)) p * v (ones x,c,t,p))
  rw [← mul_assoc,pass hb fit f inj,mul_assoc]

def nine (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m)) : Test (Frame n m T) :=
  let H := spread (seedOrder m)
  ((spreadOut T H).trans (innerPass hb fit f)).trans (spreadOut T H.symm)

/-- The data phase and extra data Hadamard cancel around every seed
unitary, even with dirty scratch and arbitrary entangled inputs. -/
theorem block_schedule (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m))
    (inj : Function.Injective (fun j => (j.1,f j))) (U : Test (PairSeed m × Bool × T)) :
    sandwich (nine hb fit f) (wire seedWires U) = usingSeed (blockFamily hb fit f) U :=
  cancel_seed (wrap (diagonal hb fit f) (spread (seedOrder m)) (mixing hb fit f inj)) U

end WideOR.Upper.Layers
