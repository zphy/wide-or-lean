import WideOR.Physical
import WideOR.Fanout
noncomputable section
namespace WideOR.Qubits

/-- The same threshold works for both errors. The last conjunct records
the estimate obtained before weakening the Boolean exponent by one. -/
theorem lowerBound (d : ℕ) (C α : ℝ) (hc : 0 < C) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ n₀ : ℕ, ∀ {Ω I : Wires} {a s : ℕ} {M : Op (State Ω)}
      (hi : I ⊆ Ω) (hw : a ∈ Ω) (ha' : a ∉ I),
      n₀ ≤ I.card → (s : ℝ) ≤ C * I.card → Circuit (net Ω) Ω d s M →
      (2 : ℝ) ^ (-(α * I.card)) ≤
        coherentError (oracle hi hw ha') (LinearMap.toContinuousLinearMap M) ∧
      (2 : ℝ) ^ (-(2 * α * I.card) - 1) ≤ booleanError (data Ω I) (readout Ω a) M ∧
      (2 : ℝ) ^ (-(2 * α * I.card)) ≤ booleanError (data Ω I) (readout Ω a) M := by
  obtain ⟨n, h⟩ := coherent d C α hc ha hu
  obtain ⟨m, g⟩ := boolean d C α hc ha hu
  refine ⟨max n m, ?_⟩
  intro Ω I a s M hi hw ha' big cost circ
  have e := g (data Ω I) (readout Ω a) (by omega) cost circ
  exact ⟨h _ _ (oracle hi hw ha') (LinearMap.toContinuousLinearMap M) (by omega) cost circ,
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans e, e⟩

theorem superlinear (d : ℕ) (C c : ℝ) (hc : 0 < C) (hr : 0 < c) :
    ∃ n₀ : ℕ, ∀ {Ω I : Wires} {a s w : ℕ} {M : Op (State Ω)}
      (hi : I ⊆ Ω) (hw : a ∈ Ω) (ha : a ∉ I),
      n₀ ≤ I.card → Ω.card = I.card + 1 + w → Circuit (net Ω) Ω d s M →
      (coherentError (oracle hi hw ha) (LinearMap.toContinuousLinearMap M)
        ≤ (2 : ℝ) ^ (-(c * I.card)) ∨
       booleanError (data Ω I) (readout Ω a) M ≤ (2 : ℝ) ^ (-(c * I.card))) →
      C * I.card < s ∧ C * I.card < w := by
  obtain ⟨n,h⟩ := obstruction d C c hc hr
  refine ⟨n, ?_⟩
  intro Ω I a s w M hi hw ha big width circ acc
  apply h (data Ω I) (readout Ω a) big width.le circ
  right
  rcases acc with clean | eval
  · exact Or.inr ⟨_,_,_,oracle hi hw ha, LinearMap.toContinuousLinearMap M, rfl, clean⟩
  · exact Or.inl eval
end WideOR.Qubits
