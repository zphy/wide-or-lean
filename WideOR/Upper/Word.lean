import WideOR.Upper.Frames

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper.Layers

variable {S : Type} [Fintype S]

def toggled (p : Port S) (x : S → Bool) := fun i => x i ^^ decide (p.site = i)

omit [Fintype S] in
theorem undo (p : Port S) : Function.Involutive (toggled p) := by
  intro x; funext i; simp [toggled]

theorem untouched (p : Port S) (x : S → Bool) :
    neighbors p (toggled p x) = neighbors p x := by
  apply prod_congr rfl
  intro i hi
  simp [toggled,(mem_erase.mp hi).1.symm]

def gauge (p : Port S) (t : ℝ) (x : S → Bool) :=
  frame (turn p t) (neighbors p x) (x p.site) (x p.site)

theorem gauge_unit (p : Port S) (t : ℝ) (x : S → Bool) : ‖gauge p t x‖ = 1 := by
  have e : ‖neighbors p x‖ = 1 := by
    unfold neighbors
    rw [norm_prod]
    exact prod_eq_one fun i _ => by split <;> simp
  cases h : x p.site <;> simp [gauge,frame,h,e]

/-- A frame for one visit, with all spectator factors removed. -/
def changeBasis (p : Port S) (t : ℝ) :=
  kick (Equiv.refl _) (gauge p t) (gauge_unit p t)

def address (p : Port S) (t : ℝ) :=
  sandwich (changeBasis p t) (pull ((undo p).toPerm (toggled p)))

theorem address_apply (p : Port S) (t : ℝ) (v : Vec (S → Bool)) (x : S → Bool) :
    address p t v (toggled p x) = (∏ i, (p.op t i).amp (x i)) * v x := by
  have eq : gauge p t x = gauge p t (toggled p x) * ∏ i, (p.op t i).amp (x i) := by
    unfold gauge
    rw [untouched,show toggled p x p.site = !(x p.site) by simp [toggled]]
    simpa only [Bool.not_not] using port_frame p t x (!(x p.site))
  change (gauge p t (toggled p x))⁻¹ *
    (gauge p t (toggled p (toggled p x)) * v (toggled p (toggled p x))) = _
  rw [undo p x,eq,mul_assoc,inv_mul_cancel_left₀]
  exact norm_ne_zero_iff.mp (by rw [gauge_unit]; norm_num)

def walk (t : ℝ) : List (Port S) → Test (S → Bool)
  | [] => LinearIsometryEquiv.refl ℂ _
  | p::ps => (address p t).trans (walk t ps)

def output (t : ℝ) (ps : List (Port S)) (x : S → Bool) :=
  fun i => x i ^^ (Port.localWord t ps i).x

/-- Multiply the selected addresses in chronological order.
The phase is evaluated on the input, before the accumulated bit flip. -/
theorem ordered (t : ℝ) (ps : List (Port S)) (v : Vec (S → Bool)) (x : S → Bool) :
    walk t ps v (output t ps x) = (∏ i, (Port.localWord t ps i).amp (x i)) * v x := by
  induction ps generalizing v x with
  | nil =>
    have id : output t ([] : List (Port S)) x = x := by
      funext i; simp [output,Port.localWord,word,Spin.identity]
    rw [id]
    simp [walk,Port.localWord,word,Spin.identity,Spin.amp]
  | cons p ps ih =>
    have e : output t (p::ps) x = output t ps (toggled p x) := by
      funext i
      simp [output,Port.localWord,word,Spin.thenOp,toggled,Port.op]
    have amp (i : S) : (Port.localWord t (p::ps) i).amp (x i) =
        (p.op t i).amp (x i) * (Port.localWord t ps i).amp (toggled p x i) :=
      Spin.compose _ _ _
    rw [e,walk,LinearIsometryEquiv.trans_apply,ih,address_apply]
    simp only [amp,prod_mul_distrib]
    ring

end WideOR.Upper.Layers
