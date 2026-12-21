import WideOR.Upper.Borrow

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

variable {S T X K : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype K]

def five (W : X → Test K) (F : Test (K × Bool × S))
    (M : Test ((Bool × K) × Bool × T)) : Test (Joint S T X K) :=
  sandwich ((wire flagWires F).trans (testOp W)) (wire middleWires M)

def JointError (V : Test (Joint S T X K)) (zero : X) (o : K) (s : S) (t : T) (ε : ℝ) :=
  ∀ v : X → Bool → Vec K, (∑ x, ∑ a, ‖v x a‖^2) = 1 →
    dist (V (pack s t (start v))) (pack s t (target zero o v)) ≤ ε

theorem flag_bound (s : S) (t : T) (o : K) {ε : ℝ} (pe : 0 ≤ ε)
    {F : Test (K × Bool × S)} (good : Accurate F o s ε) (y : Field X K)
    (norm : ‖pack s t y‖ = 1) :
    dist (wire flagWires F (pack s t y)) (flagOp o (pack s t y)) ≤ ε := by
  have h := lift_bound good pe flagWires (pack s t y)
  rw [norm,mul_one] at h
  apply h
  rintro ⟨t',x,a⟩ k f s' ne
  change pack s t y ((s',t'),x,f,a,k) = 0
  simp [pack_at,ne]

theorem middle_bound (s : S) (t : T) (o : K) {ε : ℝ} (pe : 0 ≤ ε)
    {M : Test ((Bool × K) × Bool × T)} (good : Accurate M (false,o) t ε)
    (y : Field X K) (norm : ‖pack s t y‖ = 1) :
    dist (wire middleWires M (pack s t y)) (middleOp o (pack s t y)) ≤ ε := by
  have h := lift_bound good pe middleWires (pack s t y)
  rw [norm,mul_one] at h
  apply h
  rintro ⟨s',x⟩ ⟨f,k⟩ a t' ne
  change pack s t y ((s',t'),x,f,a,k) = 0
  simp [pack_at,ne]

/-- The shorter calls use distinct scratch. The inverse flag estimate
follows from the involution of the clean circuit, even for dirty outputs. -/
theorem assembled (W : X → Test K) (zero : X) (o : K) (s : S) (t : T)
    {ε η δ : ℝ} (pe : 0 ≤ ε) (pn : 0 ≤ η)
    (F : Test (K × Bool × S)) (M : Test ((Bool × K) × Bool × T))
    (inv : Function.Involutive F) (hf : Accurate F o s ε) (hm : Accurate M (false,o) t η)
    (hw : Coherent W zero o δ) :
    JointError (five W F M) zero o s t (2*ε+η+δ) := by
  intro v hv
  let U : Test (Joint S T X K) := testOp W
  let A := (wire flagWires F).trans U
  let a := (flagOp o).trans U
  let B := (wire middleWires M).trans U.symm
  let b := (middleOp o).trans U.symm
  let C : Test (Joint S T X K) := wire flagWires F
  let c : Test (Joint S T X K) := flagOp o
  let input := pack s t (start v)
  have ni := start_unit s t v hv
  have prep : a input = pack s t (fun x => prepare (W x) o (v x)) := forward o W s t v
  have mid : b (a input) = pack s t
      (fun x f a => (W x).symm (middle (W x) o (v x) f a)) := by
    rw [prep]
    change (testOp W).symm (middleOp o _) = _
    rw [mid_action,test_unpack]
  have exactRun : c (b (a input)) = pack s t
      (fun x => undo (W x) o (middle (W x) o (v x))) := by
    rw [prep]
    change flagOp o ((testOp W).symm (middleOp o _)) = _
    rw [mid_action,backward]
  have out : five W F M input = C (B (A input)) := by
    change (wire flagWires F).symm (B (A input)) = _
    rw [wire_inverse,symmetric F inv]
  rw [out]
  apply hybrid input _ A B C a b c B.isometry C.isometry
  · change dist (U _) (U _) ≤ _
    rw [U.isometry.dist_eq]
    exact flag_bound s t o pe hf _ ni
  · change dist (U.symm _) (U.symm _) ≤ _
    rw [U.symm.isometry.dist_eq,prep]
    apply middle_bound s t o pn hm
    rw [← prep,a.norm_map]
    exact ni
  · rw [mid]
    apply flag_bound s t o pe hf
    rw [← mid,b.norm_map,a.norm_map]
    exact ni
  · rw [exactRun,pack_dist]
    exact hw v hv

end WideOR.Upper
