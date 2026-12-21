import Mathlib.Data.List.ProdSigma
import WideOR.Upper.Assignment
import WideOR.Upper.Bell
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

noncomputable section
open Finset Real
open scoped Classical
namespace WideOR.Upper
open Graph
variable {h q k : ℕ}

abbrev Site (h : ℕ) := Bool × Fin h
abbrev Pos (h : ℕ) := Site h × Fin h × Bool
abbrev Driver (q h : ℕ) := Fin q × Pos h

/-- Pack the lexicographic pair number, side and first/second address.
Left is false. The opposite index occupies the other position of the pair. -/
def visitNumber (u : Pos h) : Fin ((h*h)*4) :=
  let pair := if u.1.1 then (u.2.1,u.1.2) else (u.1.2,u.2.1)
  let slot : Fin 4 := if u.1.1 then (if u.2.2 then 3 else 2) else
    (if u.2.2 then 1 else 0)
  finProdFinEquiv (finProdFinEquiv pair,slot)

theorem distinctVisit : Function.Injective (visitNumber (h := h)) := by
  rintro ⟨⟨s,i⟩,j,b⟩ ⟨⟨t,l⟩,k,c⟩
  cases s <;> cases t <;> cases b <;> cases c <;> simp [visitNumber,and_comm]

/-- For each site, the opposite-side neighborhood grows by one at each
visit. The final bit chooses X or Y. Reversing the index gives the decreasing dyadic perturbations. -/
def port (u : Pos h) : Port (Site h) where
  site := u.1
  sign := fun i => if i.1 = u.1.1 then decide (i = u.1) && u.2.2
    else decide (i.2 ≤ u.2.1)
  label := (visitNumber u).rev.val

theorem positions : Fintype.card (Pos h) = 4*h^2 := by
  simp [Pos,Site]; ring

theorem distinguish : Function.Injective (fun u : Pos h => ((port u).site,(port u).sign)) := by
  rintro ⟨⟨s,i⟩,j,b⟩ ⟨⟨t,l⟩,k,c⟩ e
  obtain ⟨site,sg⟩ := Prod.mk.inj e
  change (s,i) = (t,l) at site
  cases site
  have self := congrFun sg (s,i)
  have left := congrFun sg (!s,j)
  have right := congrFun sg (!s,k)
  cases s <;> simp [port] at self left right <;> simp [self,le_antisymm left right]

def visitLE (x y : Driver q h) := decide (visitNumber x.2 ≤ visitNumber y.2)

def visits (D : Finset (Driver q h)) (i : Fin q) :=
  (((D.filter fun j => j.1 = i).toList.mergeSort visitLE).map fun j => port j.2)

theorem validVisits (D : Finset (Driver q h)) (i : Fin q) :
    Port.Valid (4*h^2) (visits D i) := by
  let T := (D.filter fun j => j.1 = i).toList.mergeSort visitLE
  have unique (u : Driver q h) (hu : u ∈ T) (v : Driver q h) (hv : v ∈ T)
      (e : u.2 = v.2) : u = v := Prod.ext
    ((mem_filter.mp (mem_toList.mp (List.mem_mergeSort.mp hu))).2.trans (mem_filter.mp (mem_toList.mp (List.mem_mergeSort.mp hv))).2.symm) e
  have nd : T.Nodup := (List.mergeSort_perm _ _).symm.nodup (nodup_toList _)
  unfold Port.Valid visits
  rw [List.map_map,List.map_map]
  refine ⟨nd.map_on ?_, ?_, nd.map_on ?_⟩
  · intro u hu v hv e
    exact unique u hu v hv (distinctVisit (Fin.rev_injective (Fin.ext e)))
  · intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact (visitNumber j.2).rev.isLt.trans_eq (by ring)
  · intro u hu v hv e
    exact unique u hu v hv (distinguish e)

def bellChecks (f : Driver q h → Fin (2*q)) (D : Finset (Driver q h)) :=
  dr (edges D Prod.fst f)

theorem bellDesign (room : (4*h^2) * (2*(4*h^2))^(8*k+3) < q)
    {scale : ℝ} (pos : 0 < scale) (small : scale * 2^(4*h^2) ≤ 1/4) :
    ∃ f : Driver q h → Fin (2*q), Function.Injective (fun j => (j.2,f j)) ∧
      ∀ D : Finset (Driver q h), D.Nonempty →
        ‖bellReturn scale (bellChecks f D) (visits D)‖ ≤
        max ((scale * 2^(4*h^2))^k) (exp (-(scale^2/2) * (↑(2^k : ℕ) : ℝ))) := by
  have p : 0 < 2*q := by omega
  have budget (c : Pos h) :
      (univ.filter fun j : Driver q h => j.2 = c).card +
        Fintype.card (Pos h) * (2 * Fintype.card (Pos h))^(8*k+3) < Fintype.card (Fin (2*q)) := by
    have n : (univ.filter fun j : Driver q h => j.2 = c).card ≤ q := by
      apply le_trans _ (show (univ : Finset (Fin q)).card ≤ q by simp)
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro i hi j hj e
      exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [positions,Fintype.card_fin]; omega
  let sides := [false,true]
  let slots : List (Driver q h) := List.finRange q ×ˢ
    ((sides ×ˢ List.finRange h) ×ˢ (List.finRange h ×ˢ sides))
  have cover : slots.toFinset = univ := by
    ext ⟨i,⟨a,j⟩,r,b⟩
    cases a <;> cases b <;> simp [slots,sides,List.mem_product]
  let f := greedy (⟨0,p⟩ : Fin (2*q)) (List.finRange _) (8*k+3)
    (Prod.fst : Driver q h → Fin q) Prod.snd slots.dedup
  obtain ⟨inj,sched,sparse⟩ := assign (g := 8*k+3) p slots univ cover
    Prod.fst Prod.snd (fun _ _ _ _ e => e) (by simpa only [Fintype.card_fin] using budget)
  refine ⟨f,fun _ _ e => sched (mem_univ _) (mem_univ _) e,fun D ne => ?_⟩
  apply bell_bound _ _ (validVisits D) pos small
  intro even no1
  let E := edges D Prod.fst f
  have sub : E ⊆ edges univ Prod.fst f := image_mono _ (subset_univ D)
  have len (i : Fin q) : dl E i = (visits D i).length := by
    unfold E visits
    rw [left_degree _ _ _ (inj.mono (subset_univ _))]
    simp
  have first (i : Fin q) (hi : i ∈ left E) : 2 ≤ dl E i := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have lo : 0 < dl E e.1 := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    have ex := no1 e.1
    rw [← len] at ex
    omega
  have second (i : Fin (2*q)) (hi : i ∈ right E) : 2 ≤ dr E i := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have lo : 0 < dr E e.2 := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    obtain ⟨m,eq⟩ := (show Even (dr E e.2) from even _)
    omega
  have third (i : Fin q) (hi : i ∈ left E) (no : i ∉ pairs (visits D)) : 3 ≤ dl E i := by
    have l := first i hi
    have bad : dl E i ≠ 2 := fun e => no (mem_filter.mpr ⟨mem_univ _,(len i).symm.trans e⟩)
    omega
  have en : E.Nonempty := ne.image _
  have growth := expansion (sparse.sub sub) en first second _ third (2*k) (by omega)
  by_cases enough : k ≤ (pairs (visits D)).card
  · exact Or.inl enough
  right
  have inc : left E ⊆ active (visits D) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun e => by
      have l := first i hi
      rw [len,e] at l
      simp at l⟩
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k ≤ 2*k - (pairs (visits D)).card by omega)) (growth.trans (card_le_card inc))
end WideOR.Upper
