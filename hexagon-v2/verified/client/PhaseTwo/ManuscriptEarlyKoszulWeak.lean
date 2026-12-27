import PhaseTwo.ManuscriptEarlyKoszulStage

/-! # Relations modulo positive multiples and specialization of free relations -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

/-- Two ways of reducing a cycle. A positive-degree coefficient may be
factored off, or the relation may come from the ring itself with a
module coefficient of strictly smaller degree. -/
inductive Basic (f : Arrow R X Y) (M : Parts R B) (a : D I) : (X.idx → B) → Prop
  | low {b : D I} {u : A} {x : X.idx → B} (hb : size b < size a)
      (hu : u ∈ R (a-b)) (hx : x ∈ cycles f M b) : Basic f M a (u • x)
  | coeff {b : D I} {v : B} {y : X.idx → A} (hb : size b < size a)
      (hv : v ∈ M b) (hy : y ∈ cycles f R.reg (a-b)) :
      Basic f M a (fun i => y i • v)

def trivialCycles (f : Arrow R X Y) (M : Parts R B) (a : D I) :=
  Submodule.span K {x | Basic f M a x}

def At (f : Arrow R X Y) (M : Parts R B) (n r : ℕ) : Prop :=
  ∀ a, (n:ℤ)+r < size a → cycles f M a ≤ trivialCycles f M a

def Linear (M : Parts R B) (n r : ℕ) : Prop :=
  ∀ j ≤ n, ∀ {X Y} (f : Arrow R X Y), Stage R j f → At f M j r

theorem Linear.down {j : ℕ} (h : Linear M n r) (hle : j ≤ n) : Linear M j r :=
  fun i hi => h i (hi.trans hle)

theorem Basic.mem {x : X.idx → B} (h : Basic f M a x) :
    x ∈ trivialCycles f M a := Submodule.subset_span h

theorem trivial_le : trivialCycles f M a ≤ cycles f M a := by
  apply Submodule.span_le.mpr
  rintro x (hx : Basic f M a x)
  change x ∈ cycles f M a
  cases hx with
  | low _ hu hy => simpa only [sub_add_cancel] using cycles_smul hu hy
  | coeff _ hv hy => simpa only [sub_add_cancel] using cycles_tensor hv hy

def lowerSpan (M : Parts R B) (a : D I) (P : D I → Prop) :=
  Submodule.span K {x | ∃ (b : D I) (u : A) (y : B),
    P b ∧ u ∈ R (a-b) ∧ y ∈ M b ∧ x = u • y}

def Generated (M : Parts R B) (r : ℕ) : Prop :=
  ∀ a, M a ≤ lowerSpan M a (fun b => size b ≤ r)

def Reduces (M : Parts R B) (r : ℕ) : Prop :=
  ∀ a, (r:ℤ) < size a → M a ≤ lowerSpan M a (fun b => size b < size a)

end
end PhaseTwo.Manuscript.Koszul
