import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace WideOR

abbrev Wires := Finset ℕ
abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := Module.End ℝ V
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local operator algebras. Wire numbers can be chosen arbitrarily. -/
structure Net (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  onW : Wires → Op V → Prop
  one : ∀ S, onW S 1
  mono : ∀ {S T A}, S ⊆ T → onW S A → onW T A
  mul : ∀ {S A B}, onW S A → onW S B → onW S (A * B)
  commute : ∀ {S T A B}, Disjoint S T → onW S A → onW T B → A * B = B * A

variable (L : Net V)
def IsoOn (S : Wires) (A : Op V) := L.onW S A ∧ ∀ v, ‖A v‖ = ‖v‖

/-- A supported isometry with a supported inverse. -/
structure GateOp (S : Wires) where
  f : Op V
  g : Op V
  forward : IsoOn L S f
  backward : IsoOn L S g
  fg : f * g = 1
  gf : g * f = 1

/-- Each subset denotes the positions of the ones. All other wires start at zero. -/
structure Data (I : Wires) where
  ket : Wires → V
  norm : ∀ x ⊆ I, ‖ket x‖ = 1
  X : ℕ → Op V
  flip : ∀ i ∈ I, IsoOn L {i} (X i)
  step : ∀ i ∈ I, ∀ x ⊆ I, i ∉ x → X i (ket x) = ket (insert i x)

variable {L} {I : Wires}
def Approx (b : Data L I) (J : Wires) (M : Op V) (z : V) (ε : ℝ) :=
  ∀ x ⊆ J, ‖M (b.ket x) - (if x = ∅ then z else 0)‖ ≤ ε

/-- Each surviving input has a short list of possible images of its flip.
The choice may depend on the entire history. -/
structure Cut (L : Net V) (X : ℕ → Op V) (M : Op V) (J : Wires) (B r q : ℕ) where
  S : ℕ → Wires
  size : ∀ i ∈ J, (S i).card ≤ B
  orig : ∀ i ∈ J, i ∈ S i
  sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)
  H : Type
  hs : Finset H
  count : hs.card ≤ 2 ^ q
  term : H → Op V
  total : ∑ h ∈ hs, term h = M
  options : ∀ i ∈ J, ∃ Y : Finset (Op V), Y.card ≤ r ∧
    (∀ y ∈ Y, IsoOn L (S i) y) ∧
    ∀ h ∈ hs, ∃ y ∈ Y, term h * X i = y * term h

end WideOR
