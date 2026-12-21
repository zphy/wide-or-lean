import WideOR.Upper.Spare
import WideOR.Upper.Realize

noncomputable section
open Finset Real
namespace WideOR.Upper
variable {n b m k h q : ℕ} {tol scale : ℝ}

private theorem transfer {K : Type} (t u : Fintype K) (o : K) (r : ℂ)
    (h : ∃ W : @Test K t, @ret K t W o = r) :
    ∃ W : @Test K u, @ret K u W o = r := by
  cases Subsingleton.elim t u
  exact h

def BlockTest (hb : 0 < b) (fit : n ≤ m*b) (ε : ℝ) :=
  ∃ f : Slots n → Fin (2*m), Function.Injective (fun j => (j.1,f j)) ∧
    Certified (pzero (Fin (2*m)) (Fin m))
      (fun D => phaseReturn b (checks f D) (weight hb fit D)) ε

theorem blockTest (hb : 0 < b) (fit : n ≤ m*b)
    (room : (b*3) * (2*(b*3))^(4*k+3) < m)
    (err : 2 * exp (-(π^2 * (↑(2^k : ℕ) : ℝ) / (8 * (b:ℝ)^2))) ≤ tol) :
    BlockTest hb fit tol := by
  obtain ⟨f,inj,bound⟩ := blockDesign hb fit room
  refine ⟨f,inj,?_⟩
  apply certify (β := exp (-(π^2 * (↑(2^k : ℕ) : ℝ) / (8 * (b:ℝ)^2))))
  · positivity
  · exact bound
  · exact err
  · intro D
    exact transfer _ _ _ _ (realizePhase b (checks f D) (weight hb fit D))

def BellTest (q h spare : ℕ) (t ε : ℝ) :=
  ∃ f : Driver q h → Fin (2*q), Function.Injective (fun j => (j.2,f j)) ∧
    Certified ((fun _ : Fin spare => false), bzero (Fin (2*q)) (Fin q) (Site h))
      (fun D => bellReturn t (bellChecks f D) (visits D)) ε

theorem bellTest (spare : ℕ) (room : (4*h^2) * (2*(4*h^2))^(8*k+3) < q)
    (pos : 0 < scale) (small : scale * 2^(4*h^2) ≤ 1/4)
    (err : 2 * max ((scale * 2^(4*h^2))^k)
      (exp (-(scale^2/2) * (↑(2^k : ℕ) : ℝ))) ≤ tol) :
    BellTest q h spare scale tol := by
  obtain ⟨f,inj,bound⟩ := bellDesign room pos small
  refine ⟨f,inj,?_⟩
  apply certify (β := max ((scale * 2^(4*h^2))^k)
      (exp (-(scale^2/2) * (↑(2^k : ℕ) : ℝ))))
  · positivity
  · exact bound
  · exact err
  · intro D
    have r : ∃ W : Test (BellSeed (Fin (2*q)) (Fin q) (Site h)),
        ret W (bzero (Fin (2*q)) (Fin q) (Site h)) =
          bellReturn scale (bellChecks f D) (visits D) :=
      transfer _ _ _ _ (realizeBell (bellChecks f D) (visits D) scale)
    obtain ⟨W,e⟩ := r
    exact ⟨withSpare _ W,(spare_return _ _ _).trans e⟩

end WideOR.Upper
