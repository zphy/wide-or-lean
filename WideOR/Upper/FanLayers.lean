import WideOR.Upper.Diagonal

noncomputable section
open Finset Real
open scoped Classical
namespace WideOR.Upper
namespace Layers

variable {n b m r : ℕ}

/-- Fan out the jth control to all data bits i with a(i)=j. Data and
control labels belong to distinct registers. -/
def fire (a : Fin n → Fin r) (z : Probes r) (x : Probes n) : Probes n :=
  fun i => x i ^^ z (a i)

theorem disjoint (a : Fin n → Fin r) {i j : Fin r} (ne : i ≠ j) :
    Disjoint (univ.filter fun k => a k = i) (univ.filter fun k => a k = j) := by
  rw [Finset.disjoint_left]
  exact fun k h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)

theorem fan_count (a : Fin n → Fin r) :
    ∑ j, ((univ.filter fun k => a k = j).card + 1) = n+r := by
  rw [sum_add_distrib,← card_eq_sum_card_fiberwise (f := a) (fun _ _ => mem_univ _)]
  simp

theorem twice (a : Fin n → Fin r) (z : Probes r) : Function.Involutive (fire a z) := by
  intro x; funext i; simp [fire]

def bit (x : Bool) : ℝ := x.toNat

theorem split_angle (θ : ℝ) (x z : Bool) :
    cis (θ/2 * bit z) * cis (-(θ/2) * bit (x ^^ z)) =
    cis (-(θ/2) * bit x) * cis (θ * bit x * bit z) := by
  rw [← cis_add,← cis_add]
  congr 1
  cases x <;> cases z <;> simp [bit]; ring

theorem cis_times (θ : ℝ) (k : ℕ) : cis θ ^ k = cis (θ*k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,← cis_add,Nat.cast_succ,mul_add,mul_one]

def residual (b : ℕ) (x : Probes n) := ∏ i, cis (-(π/b/2) * bit (x i))

/-- The middle rotation layer evaluated just after the first fanout.
The next identical fanout restores every data bit by twice. -/
def rotations (b : ℕ) (a : Fin n → Fin m) (z : Probes m) (y : Probes n) :=
  (∏ j, cis ((π/b/2 * bit (z j)) * (univ.filter fun i => a i = j).card)) *
  ∏ i, cis (-(π/b/2) * bit (y i))

theorem phase_layer (hb : 0 < b) (fit : n ≤ m*b) (x : Probes n) (z : Probes m) :
    rotations b (group hb fit) z (fire (group hb fit) z x) =
      residual b x * ∏ j, if z j then cis (π * weight hb fit (ones x) j / b) else 1 := by
  let a := group hb fit
  let θ := π / b
  have first : ∏ j, cis ((θ/2 * bit (z j)) * (univ.filter fun i => a i = j).card) =
      ∏ i, cis (θ/2 * bit (z (a i))) := by
    rw [← prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := a) (fun _ _ => mem_univ _)
      (fun j => cis (θ/2 * bit (z j)))]
    simp only [prod_const,cis_times]
  have last : ∏ i, cis (θ * bit (x i) * bit (z (a i))) =
      ∏ j, if z j then cis (π * weight hb fit (ones x) j / b) else 1 := by
    let g := fun j => cis (θ * bit (z j))
    have term (i : Fin n) : cis (θ * bit (x i) * bit (z (a i))) =
        if x i then g (a i) else 1 := by
      cases x i <;> simp [g,bit]
    simp only [term]
    rw [← prod_filter]
    change ∏ i ∈ ones x, g (a i) = _
    rw [← prod_fiberwise_of_maps_to' (s := ones x) (t := univ) (g := a) (fun _ _ => mem_univ _) g]
    apply prod_congr rfl; intro j _
    rw [prod_const]
    change cis (θ * bit (z j)) ^ weight hb fit (ones x) j = _
    rw [cis_times]
    cases h : z j <;> simp [bit,θ]
    congr 1; ring
  unfold rotations
  rw [first,← prod_mul_distrib]
  simp only [fire,a,θ,split_angle,prod_mul_distrib]
  rw [last]; rfl


theorem hsign (u x v : Bool) : hentry (u ^^ v) x =
    hentry u x * (if x then (if v then -1 else 1) else 1) := by
  cases u <;> cases x <;> cases v <;> simp [hentry]

theorem fan_sign (a : Fin n → Fin r) (z : Probes r) (u x : Probes n) :
    walshEntry (fire a z u) x = walshEntry u x *
      ∏ i ∈ ones x, (if z (a i) then (-1:ℂ) else 1) := by
  unfold walshEntry fire
  simp only [hsign,prod_mul_distrib]
  rw [← prod_filter]
  rfl

def rowMap (f : Slots n → Fin (2*m)) (c : Fin 3) := fun i => f (i,c)

def three (f : Slots n → Fin (2*m)) (y : Probes (2*m)) (u : Probes n) :=
  fire (rowMap f 0) y (fire (rowMap f 1) y (fire (rowMap f 2) y u))

theorem check_sign (f : Slots n → Fin (2*m)) (inj : Function.Injective (fun j => (j.1,f j)))
    (D : Finset (Fin n)) (y : Probes (2*m)) :
    checkPhase (checks f D) y = ∏ j ∈ D ×ˢ (univ : Finset (Fin 3)),
      if y (f j) then (-1:ℂ) else 1 := by
  let J := D ×ˢ (univ : Finset (Fin 3))
  let g := fun z => if y z then (-1:ℂ) else 1
  change _ = ∏ j ∈ J, g (f j)
  rw [← prod_fiberwise_of_maps_to' (s := J) (t := univ) (g := f) (fun _ _ => mem_univ _) g]
  apply prod_congr rfl; intro i _
  have count : checks f D i = (J.filter fun j => f j = i).card :=
    Graph.right_degree J Prod.fst f inj.injOn i
  rw [prod_const,count]
  cases e : y i <;> simp [g,e]

theorem three_sign (f : Slots n → Fin (2*m)) (inj : Function.Injective (fun j => (j.1,f j)))
    (y : Probes (2*m)) (u x : Probes n) :
    walshEntry (three f y u) x = walshEntry u x * checkPhase (checks f (ones x)) y := by
  rw [three,fan_sign,fan_sign,fan_sign,check_sign _ inj,prod_product]
  have fin3 : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [fin3]
  simp only [prod_insert (by decide : (0:Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    prod_insert (by decide : (1:Fin 3) ∉ ({2} : Finset (Fin 3))),
    prod_singleton,prod_mul_distrib,rowMap]
  ac_rfl

/-- Entry of a pass between the two seed Hadamards. The control
labels stay fixed. Only the data Hadamard mixes input labels. -/
theorem pass (hb : 0 < b) (fit : n ≤ m*b) (f : Slots n → Fin (2*m))
    (inj : Function.Injective (fun j => (j.1,f j)))
    (x u : Probes n) (y : Probes (2*m)) (z : Probes m) :
    walshEntry (three f y u) x * rotations b (group hb fit) z (fire (group hb fit) z x) =
      walshEntry u x * residual b x *
        blockDiagonal b (checks f (ones x)) (weight hb fit (ones x)) ((y,z),()) := by
  rw [three_sign f inj,phase_layer,blockDiagonal]
  ring

end Layers
end WideOR.Upper
