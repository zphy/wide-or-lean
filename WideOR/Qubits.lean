import WideOR.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset
noncomputable section
open scoped Classical
namespace WideOR.Qubits

abbrev Bits (Ω : Wires) := ↥Ω → Bool
abbrev State (Ω : Wires) := EuclideanSpace ℂ (Bits Ω)
variable {Ω : Wires}

def bit (i : ℕ) (x : Bits Ω) := if h : i ∈ Ω then x ⟨i,h⟩ else false

def toggle (T : Wires) (x : Bits Ω) : Bits Ω :=
  fun j => if j.val ∈ T then !(x j) else x j

theorem twice (T : Wires) : Function.Involutive (toggle (Ω := Ω) T) := by
  intro x
  funext j
  by_cases h : j.val ∈ T <;> simp [toggle,h]

theorem outside {i : ℕ} {T : Wires} (h : i ∉ T) (x : Bits Ω) :
    bit i (toggle T x) = bit i x := by simp [bit,toggle,h]

def pull (f : Bits Ω → Bits Ω) : Op (State Ω) where
  toFun v := WithLp.toLp 2 fun x => v (f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_norm {f : Bits Ω → Bits Ω} (hf : Function.Involutive f) (v : State Ω) :
    ‖pull f v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Equiv.sum_comp (hf.toPerm f) (fun i => ‖v i‖ ^ 2))

theorem pull_sq {f : Bits Ω → Bits Ω} (hf : Function.Involutive f) :
    pull f * pull f = 1 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change v (f (f i)) = v i
  rw [hf i]

/-- Every two-by-two complex matrix acts by combining the same row's
unchanged and flipped amplitudes. -/
def site (Ω : Wires) (i : ℕ) (a b : Bool → ℂ) : Op (State Ω) where
  toFun v := WithLp.toLp 2 fun x => a (bit i x) * v x + b (bit i x) * v (toggle {i} x)
  map_add' := by
    intro v w
    apply PiLp.ext
    intro x
    simp only [PiLp.add_apply]
    ring
  map_smul' := by
    intro c v
    apply PiLp.ext
    intro x
    simp only [PiLp.smul_apply, RingHom.id_apply, Complex.real_smul]
    ring

theorem site_apply (i : ℕ) (a b : Bool → ℂ) (v : State Ω) (x : Bits Ω) :
    site Ω i a b v x = a (bit i x) * v x + b (bit i x) * v (toggle {i} x) := rfl

theorem site_comm {i j : ℕ} (h : i ≠ j) (a b c d : Bool → ℂ) :
    Commute (site Ω i a b) (site Ω j c d) := by
  have flip (x : Bits Ω) : toggle {i} (toggle {j} x) = toggle {j} (toggle {i} x) := by
    funext k
    by_cases hi : k.val = i <;> by_cases hj : k.val = j <;> simp [toggle,hi,hj,h,Ne.symm h]
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [Module.End.mul_apply, site_apply, outside (show i ∉ ({j} : Wires) by simp [h]),
    outside (show j ∉ ({i} : Wires) by simp [Ne.symm h]), flip]
  ring

/-- The double commutant of all single-site matrices on the indicated wires. -/
def net (Ω : Wires) : Net (State Ω) where
  onW S A := ∀ B : Op (State Ω), (∀ i ∈ S, ∀ a b, Commute (site Ω i a b) B) → Commute A B
  one := fun _ B _ => Commute.one_left B
  mono := fun h p B k => p B (fun i hi => k i (h hi))
  mul := fun p q B k => (p B k).mul_left (q B k)
  commute := by
    intro S T A B dis la lb
    apply la B
    intro i hi a b
    apply Commute.symm
    apply lb
    intro j hj c d
    exact site_comm (show j ≠ i from fun e => disjoint_left.mp dis hi (e ▸ hj)) _ _ _ _

theorem onSite (i : ℕ) (a b : Bool → ℂ) : (net Ω).onW {i} (site Ω i a b) :=
  fun _ k => k i (mem_singleton_self _) a b

def X (Ω : Wires) (i : ℕ) := pull (toggle (Ω := Ω) {i})

def xGate (Ω : Wires) (i : ℕ) : GateOp (net Ω) {i} := by
  have eq : X Ω i = site Ω i (fun _ => 0) (fun _ => 1) := by
    apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    rw [site_apply, zero_mul, one_mul, zero_add]
    rfl
  have hl : IsoOn (net Ω) {i} (X Ω i) :=
    ⟨eq.symm ▸ onSite i _ _, pull_norm (twice _)⟩
  exact ⟨_, _, hl, hl, pull_sq (twice _), pull_sq (twice _)⟩

def proj (Ω : Wires) (i : ℕ) (z : Bool) :=
  site Ω i (fun b => if b = z then 1 else 0) (fun _ => 0)

theorem proj_apply (i : ℕ) (z : Bool) (v : State Ω) (x : Bits Ω) :
    proj Ω i z v x = if bit i x = z then v x else 0 := by
  rw [proj, site_apply]; split <;> simp

def readout (Ω : Wires) (i : ℕ) : Readout (net Ω) where
  wire := i
  P := proj Ω i false
  loc := onSite _ _ _
  contract := by
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply sum_le_sum
    intro x _
    rw [proj_apply]
    split <;> simp

def bits (Ω S : Wires) : Bits Ω := fun i => decide (i.val ∈ S)
def basis (Ω S : Wires) : State Ω := EuclideanSpace.single (bits Ω S) 1

theorem onBasis {f : Bits Ω → Bits Ω} (hf : Function.Involutive f)
    {S T : Wires} (e : f (bits Ω S) = bits Ω T) :
    pull f (basis Ω S) = basis Ω T := by
  apply PiLp.ext
  intro x
  change basis Ω S (f x) = basis Ω T x
  have heq : f x = bits Ω S ↔ x = bits Ω T := by rw [← e]; exact hf.eq_iff
  simp [basis, heq]

def data (Ω I : Wires) : Data (net Ω) I where
  ket := basis Ω
  norm := by intros; simp [basis]
  X := X Ω
  flip := fun i _ => (xGate Ω i).forward
  step := by
    intro i _ S _ h
    apply onBasis (twice {i})
    funext j
    by_cases e : j.val = i <;> simp [toggle,bits,e,h]

end WideOR.Qubits
