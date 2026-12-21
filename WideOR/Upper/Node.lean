import WideOR.Upper.Product
import WideOR.Upper.Exact
import WideOR.Upper.Layout

open Finset
open scoped Classical
noncomputable section
namespace WideOR.Upper

def answer {D : Type} (zero d : D) (a : Bool) := if d = zero then a else !a

variable {D S : Type} [Fintype D] [Fintype S]

omit [Fintype D] in
theorem answer_twice (z d : D) (a : Bool) : answer z d (answer z d a) = a := by
  by_cases e : d = z <;> simp [answer,e]

theorem get_column (z : D) (s : S) (W : D → Test (Bool × S))
    (good : Accurate (branches W) z s 0) (d : D) (a : Bool) :
    W d (ket (a,s) 1) = ket (answer z d a,s) 1 := by
  have h := good (ket (d,a,s) 1) (by
    intro j b k ne; simp [ne])
  rw [zero_mul,dist_le_zero] at h
  have e : slice (ket (d,a,s) 1) d = ket (a,s) 1 := by
    apply PiLp.ext; rintro ⟨b,k⟩; simp [slice]
  rw [← e]
  apply PiLp.ext; rintro ⟨b,k⟩
  change branches W (ket (d,a,s) 1) (d,b,k) = _
  rw [h,flip_apply]
  by_cases eq : d = z <;> cases a <;> cases b <;> simp [answer,eq]

theorem from_columns (z : D) (s : S) (W : D → Test (Bool × S))
    (cols : ∀ d a, W d (ket (a,s) 1) = ket (answer z d a,s) 1) :
    Accurate (branches W) z s 0 := by
  intro v fresh
  rw [zero_mul,dist_le_zero]
  apply PiLp.ext; rintro ⟨d,b,k⟩
  have e : slice v d = ∑ a, v (d,a,s) • ket (a,s) 1 := by
    apply PiLp.ext; rintro ⟨a,r⟩
    simp only [Fintype.sum_bool,PiLp.add_apply,PiLp.smul_apply,ket_apply,smul_eq_mul]
    change v (d,a,r) = _
    by_cases hr : r = s
    · cases a <;> simp [hr]
    · rw [fresh d a r hr]; simp [hr]
  change W d (slice v d) (b,k) = _
  rw [e,map_sum,flip_apply]
  simp only [Fintype.sum_bool,map_smul,cols,PiLp.add_apply,PiLp.smul_apply,ket_apply,smul_eq_mul]
  by_cases hk : k = s
  · by_cases hd : d = z <;> cases b <;> simp [answer,hd,hk]
  · rw [fresh d _ k hk]; simp [hk]

theorem branch_inv (W : D → Test S) (h : ∀ d, Function.Involutive (W d)) :
    Function.Involutive (branches W) := by
  intro v; apply PiLp.ext; rintro ⟨d,k⟩
  exact congrArg (fun w : Vec S => w k) (h d (slice v d))

/-- A clean exact OR node with the input kept as control. -/
structure Node (n : ℕ) where
  aux : Type
  [fin : Fintype aux]
  zero : aux
  gate : Probes n → Test (Bool × aux)
  column : ∀ x a, gate x (ket (a,zero) 1) = ket (answer (emptyProbes n) x a,zero) 1
  twice : ∀ x, Function.Involutive (gate x)

attribute [instance] Node.fin

def wt {n : ℕ} (x : Probes n) := (ones x).card

theorem wt_pos {n : ℕ} (x : Probes n) (ne : x ≠ emptyProbes n) : 0 < wt x :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => ne (ones.injective
    (e.trans (by ext i; simp [ones,emptyProbes])))))

def leaf (n : ℕ) : Node n where
  aux := Probes (bitsNeeded n)
  zero := emptyProbes _
  gate x := sandwich (withSpare Bool (compress (bitsNeeded n) (wt x))) (subsetOR _)
  column := by
    apply get_column
    exact compressed_exact wt (emptyProbes n) (by simp [wt,ones,emptyProbes]) wt_pos
      (by
        intro d
        have b : (ones d).card ≤ n := by simpa using card_le_univ (ones d)
        exact b.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  twice := by
    intro x
    rw [subset_correct]
    exact sandwich_twice _ _ (probe_twice _)

end WideOR.Upper
