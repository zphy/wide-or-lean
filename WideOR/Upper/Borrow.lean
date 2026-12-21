import WideOR.Upper.Lift

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

/-- Two disjoint scratch registers, driver, flag, answer and borrowed input. -/
abbrev Joint (S T X K : Type) := (S × T) × X × Bool × Bool × K
abbrev Field (X K : Type) := X → Bool → Bool → Vec K
variable {S T X K : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype K]

def flagWires : Joint S T X K ≃ (T × X × Bool) × K × Bool × S where
  toFun | ((s,t),x,f,a,k) => ((t,x,a),k,f,s)
  invFun | ((t,x,a),k,f,s) => ((s,t),x,f,a,k)
  left_inv _ := rfl
  right_inv _ := rfl

def middleWires : Joint S T X K ≃ (S × X) × (Bool × K) × Bool × T where
  toFun | ((s,t),x,f,a,k) => ((s,x),(f,k),a,t)
  invFun | ((s,x),(f,k),a,t) => ((s,t),x,f,a,k)
  left_inv _ := rfl
  right_inv _ := rfl

def testOp (W : X → Test K) : Test (Joint S T X K) :=
  withSpare (S × T) (branches fun x => withSpare Bool (withSpare Bool (W x)))

def pack (s : S) (t : T) (y : Field X K) : Vec (Joint S T X K) :=
  WithLp.toLp 2 fun ⟨p,x,f,a,k⟩ => if p = (s,t) then y x f a k else 0

omit [Fintype S] [Fintype T] [Fintype X] [Fintype K] in
theorem pack_at (s : S) (t : T) (y : Field X K) (p : S × T) (x : X) (f a : Bool) (k : K) :
    pack s t y (p,x,f,a,k) = if p = (s,t) then y x f a k else 0 := rfl

theorem pack_norm (s : S) (t : T) (y : Field X K) :
    ‖pack s t y‖^2 = ∑ x, ∑ f, ∑ a, ‖y x f a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_eq_single (s,t)]
  · simp only [Fintype.sum_prod_type,pack_at,if_true,EuclideanSpace.norm_sq_eq]
  · intro p _ ne
    simp only [Fintype.sum_prod_type,pack_at,if_neg ne,norm_zero,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
  · simp

theorem pack_dist (s : S) (t : T) (y z : Field X K) :
    dist (pack s t y) (pack s t z) =
      Real.sqrt (∑ x, ∑ f, ∑ a, ‖y x f a - z x f a‖^2) := by
  have e : pack s t y - pack s t z = pack s t (fun x f a => y x f a - z x f a) := by
    apply PiLp.ext; rintro ⟨p,x,f,a,k⟩
    by_cases h : p = (s,t) <;> simp [pack_at,h]
  rw [dist_eq_norm,e,← Real.sqrt_sq (norm_nonneg _),pack_norm]

theorem test_pack (W : X → Test K) (s : S) (t : T) (y : Field X K) :
    testOp W (pack s t y) = pack s t (fun x f a => W x (y x f a)) := by
  apply PiLp.ext; rintro ⟨p,x,f,a,k⟩
  change W x (WithLp.toLp 2 (fun i => pack s t y (p,x,f,a,i))) k = _
  by_cases e : p = (s,t)
  · simp only [pack_at,e,if_true]
  · simp only [pack_at,if_neg e]
    exact congrArg (fun z : Vec K => z k) (map_zero (W x))

theorem test_unpack (W : X → Test K) (s : S) (t : T) (y : Field X K) :
    (testOp W).symm (pack s t y) = pack s t (fun x f a => (W x).symm (y x f a)) :=
  test_pack (fun x => (W x).symm) s t y

def start (v : X → Bool → Vec K) : Field X K := fun x f a => if f then 0 else v x a

def target (zero : X) (o : K) (v : X → Bool → Vec K) : Field X K :=
  fun x => ideal o (v x) (decide (x ≠ zero))

theorem start_unit (s : S) (t : T) (v : X → Bool → Vec K)
    (norm : ∑ x, ∑ a, ‖v x a‖^2 = 1) : ‖pack s t (start v)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [pack_norm,one_pow,← norm]
  apply sum_congr rfl; intro x _
  simp [start]

def flagOp (o : K) : Test (Joint S T X K) := wire flagWires (exactFlip o S)
def middleOp (o : K) : Test (Joint S T X K) := wire middleWires (exactFlip (false,o) T)

theorem flag_action (o : K) (s : S) (t : T) (y : Field X K) :
    flagOp o (pack s t y) = pack s t (fun x f a =>
      WithLp.toLp 2 fun i => y x (if i = o then f else !f) a i) := by
  apply PiLp.ext; rintro ⟨⟨s',t'⟩,x,f,a,i⟩
  change pack s t y ((s',t'),x,if i = o then f else !f,a,i) = _
  rfl

theorem forward (o : K) (W : X → Test K) (s : S) (t : T) (v : X → Bool → Vec K) :
    testOp W (flagOp o (pack s t (start v))) =
      pack s t (fun x => prepare (W x) o (v x)) := by
  rw [flag_action,test_pack]
  congr 1; funext x f a
  unfold prepare
  congr 1; apply PiLp.ext; intro i
  by_cases h : i = o <;> cases f <;> simp [start,h]

theorem mid_action (o : K) (W : X → Test K) (s : S) (t : T) (v : X → Bool → Vec K) :
    middleOp o (pack s t (fun x => prepare (W x) o (v x))) =
      pack s t (fun x => middle (W x) o (v x)) := by
  apply PiLp.ext; rintro ⟨⟨s',t'⟩,x,f,a,i⟩
  rw [middleOp,wire_apply]
  change exactFlip (false,o) T (part middleWires
    (pack s t (fun x => prepare (W x) o (v x))) (s',x)) ((f,i),a,t') = _
  rw [flip_apply,part_apply]
  by_cases h : f = false ∧ i = o <;> simp [middleWires,pack_at,middle,h]

theorem backward (o : K) (W : X → Test K) (s : S) (t : T) (y : Field X K) :
    flagOp o ((testOp W).symm (pack s t y)) =
      pack s t (fun x => undo (W x) o (y x)) := by
  rw [test_unpack,flag_action]; rfl

end WideOR.Upper
