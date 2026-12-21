import WideOR.Upper.Register

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {Ω R K I : Type} [Fintype Ω] [Fintype R] [Fintype K] [Fintype I]

theorem wire_basis (e : Ω ≃ R × K) (W : Test K) (x y : Ω)
    (same : (e x).1 = (e y).1)
    (step : W (ket (e x).2 1) = ket (e y).2 1) :
    wire e W (ket x 1) = ket y 1 := by
  have aux (z : Ω) (r : R) :
      part e (ket z 1) r = if r = (e z).1 then ket (e z).2 1 else 0 := by
    apply PiLp.ext; intro i
    rw [part_apply,ket_apply,Equiv.symm_apply_eq,Prod.ext_iff]
    by_cases a : r = (e z).1 <;> simp [a]
  apply (pull e.symm).injective; apply PiLp.ext; rintro ⟨r,k⟩
  change part e (wire e W (ket x 1)) r k = part e (ket y 1) r k
  rw [part_wire,aux,aux,same]
  split <;> simp only [step,map_zero]

theorem branch_basis (U : I → Test K) (i : I) (x y : K)
    (h : U i (ket x 1) = ket y 1) :
    branches U (ket (i,x) 1) = ket (i,y) 1 := by
  apply PiLp.ext; rintro ⟨j,k⟩
  have aux : slice (ket (i,x) 1) j = if j = i then ket x 1 else 0 := by
    apply PiLp.ext; intro z; by_cases e : j = i <;> simp [slice,e]
  change U j (slice (ket (i,x) 1) j) k = _
  rw [aux]; by_cases e : j = i <;> simp [e,h]

variable [DecidableEq I]

def slot (K : Type) (i : I) : (I → K) ≃ ({j : I // j ≠ i} → K) × K :=
  (Equiv.piSplitAt i (fun _ => K)).trans (Equiv.prodComm _ _)

/-- Actions on disjoint registers. A list fixes an order for the
denotation. Each site occurs once in the full product. -/
def each (U : I → Test K) : List I → Test (I → K)
  | [] => LinearIsometryEquiv.refl ℂ _
  | i::l => (each U l).trans (wire (slot K i) (U i))

theorem each_basis (U : I → Test K) (x y : I → K)
    (h : ∀ i, U i (ket (x i) 1) = ket (y i) 1) (l : List I) (nd : l.Nodup) :
    each U l (ket x 1) = ket (fun i => if i ∈ l then y i else x i) 1 := by
  induction l with
  | nil => simp [each]
  | cons i l ih =>
    obtain ⟨no,fresh⟩ := List.nodup_cons.mp nd
    rw [each,LinearIsometryEquiv.trans_apply,ih fresh]
    apply wire_basis
    · funext j
      change (if j.val ∈ l then y j.val else x j.val) =
        (if j.val ∈ i::l then y j.val else x j.val)
      simp [j.property]
    · change U i (ket (if i ∈ l then y i else x i) 1) =
        ket (if i ∈ i::l then y i else x i) 1
      simp [no,h]

def parallel (U : I → Test K) := each U (univ : Finset I).toList

theorem parallel_basis (U : I → Test K) (x y : I → K)
    (h : ∀ i, U i (ket (x i) 1) = ket (y i) 1) :
    parallel U (ket x 1) = ket y 1 := by
  simpa [parallel] using each_basis U x y h univ.toList (nodup_toList _)

end WideOR.Upper
