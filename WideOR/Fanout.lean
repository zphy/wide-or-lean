import WideOR.Qubits
open Finset
noncomputable section
open scoped Classical
namespace WideOR.Qubits
variable {Ω G T : Wires} {c : ℕ}

theorem branch_local {A : Op (State Ω)} (h : Branch (net Ω) c G A) :
    (net Ω).onW G A := by
  induction h with
  | control _ loc => exact loc
  | target _ i _ a ih =>
    exact (net Ω).mul ((net Ω).mono (by simp) a.forward.1)
      ((net Ω).mono (subset_insert _ _) ih)

theorem fanParts (Ω : Wires) (hc : c ∉ T) :
    Branch (net Ω) c (insert c T) (proj Ω c false) ∧
    Branch (net Ω) c (insert c T) (pull (toggle T) * proj Ω c true) := by
  induction T using Finset.induction_on with
  | empty =>
    have id : pull (toggle (Ω := Ω) ∅) = 1 := by
      apply LinearMap.ext
      intro v
      apply PiLp.ext
      intro x
      change v (toggle ∅ x) = v x
      simp [show toggle ∅ x = x by funext j; simp [toggle]]
    rw [id, one_mul]
    exact ⟨.control _ (onSite _ _ _), .control _ (onSite _ _ _)⟩
  | @insert i T hi ih =>
    obtain ⟨ne, hn⟩ := (show c ≠ i ∧ c ∉ T by simpa using hc)
    obtain ⟨a,b⟩ := ih hn
    have fresh : i ∉ insert c T := by simp [hi, Ne.symm ne]
    rw [insert_comm]
    have e : pull (toggle (Ω := Ω) (insert i T)) = X Ω i * pull (toggle T) := by
      apply LinearMap.ext
      intro v
      apply PiLp.ext
      intro x
      change v (toggle (insert i T) x) = v (toggle T (toggle {i} x))
      apply congrArg (fun z : Bits Ω => v z)
      funext j
      by_cases h : j.val = i <;> simp [toggle,h,hi]
    rw [e, mul_assoc]
    have a' := a.target i fresh (GateOp.id _ _)
    change Branch _ _ _ (1 * _) at a'
    rw [one_mul] at a'
    exact ⟨a', b.target i fresh (xGate Ω i)⟩

def fanBits (c : ℕ) (T : Wires) (x : Bits Ω) := if bit c x then toggle T x else x

theorem fan_round (Ω : Wires) (hc : c ∉ T) :
    Round (net Ω) (insert c T) (pull (fanBits c T)) := by
  have inv : Function.Involutive (fanBits (Ω := Ω) c T) := by
    intro x
    cases h : bit c x <;> simp [fanBits, h, outside hc, twice T x]
  let A := pull (fanBits (Ω := Ω) c T)
  let F := fun z : Bool => if z then pull (toggle T) * proj Ω c true else proj Ω c false
  obtain ⟨a,b⟩ := fanParts Ω hc
  have sum : F false + F true = A := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    change proj Ω c false v x + proj Ω c true v (toggle T x) = v (fanBits c T x)
    rw [proj_apply, proj_apply, outside hc]
    cases h : bit c x <;> simp [fanBits,h]
  have loc : (net Ω).onW (insert c T) A := by
    rw [← sum]
    intro B h
    exact (branch_local a B h).add_left (branch_local b B h)
  have iso : IsoOn (net Ω) (insert c T) A := ⟨loc, pull_norm inv⟩
  let u : GateOp (net Ω) (insert c T) := ⟨A,A,iso,iso,pull_sq inv,pull_sq inv⟩
  exact .fan u rfl c (mem_insert_self _ _) F sum (by intro z; cases z; exact a; exact b)

/-- Any one-qubit matrix together with its isometric inverse fits the syntax. -/
theorem site_round (i : ℕ) (a b u v : Bool → ℂ)
    (f : ∀ x : State Ω, ‖site Ω i a b x‖ = ‖x‖)
    (g : ∀ x : State Ω, ‖site Ω i u v x‖ = ‖x‖)
    (fg : site Ω i a b * site Ω i u v = 1) (gf : site Ω i u v * site Ω i a b = 1) :
    Round (net Ω) {i} (site Ω i a b) :=
  .small ⟨_,_,⟨onSite _ _ _,f⟩,⟨onSite _ _ _,g⟩,fg,gf⟩ (by simp)
end WideOR.Qubits
