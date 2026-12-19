import CharTwo.CanonicalResolution
import CharTwo.IndexedAlgebra

/-! # Homogeneous terms and the torsion subcomplex of the injective resolution -/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (U : IndexedAlgebra K R ℤ)

/-- The irrelevant ideal of the nonnegatively graded ring. -/
def irrelevant : Ideal R := Ideal.span {x | ∃ j : ℤ, 0 < j ∧ x ∈ U.space j}

/-- Homogeneous coinduced vectors have a fixed degree shift on every input. -/
def homogeneous : (n : ℕ) → ℤ → Submodule K (I K R n)
  | 0, j => U.space j
  | n+1, j => {
    carrier := {x | ∀ i (a : R), a ∈ U.space i → atArg K R n x a ∈ homogeneous n (j+i)}
    zero_mem' := fun _ _ _ => (homogeneous n _).zero_mem
    add_mem' := fun hx hy i a ha => (homogeneous n _).add_mem (hx i a ha) (hy i a ha)
    smul_mem' := fun c _ hx i a ha => (homogeneous n _).smul_mem c (hx i a ha) }

theorem homogeneous_succ {n : ℕ} {j : ℤ} {x : I K R (n+1)} :
    x ∈ homogeneous U (n+1) j ↔ ∀ i (a : R), a ∈ U.space i →
      atArg K R n x a ∈ homogeneous U n (j+i) := Iff.rfl

theorem homogeneous_smul {n : ℕ} {i j : ℤ} {a : R} {x : I K R n}
    (ha : a ∈ U.space i) (hx : x ∈ homogeneous U n j) :
    a • x ∈ homogeneous U n (i+j) := by
  cases n with
  | zero => exact U.mul ha hx
  | succ n =>
    intro l b hb
    rw [at_smul, show i+j+l = j+(l+i) by omega]
    exact (homogeneous_succ U).mp hx _ _ (U.mul hb ha)

theorem homogeneous_d {n : ℕ} {j : ℤ} {x : I K R n} (hx : x ∈ homogeneous U n j) :
    differential K R n x ∈ homogeneous U (n+1) j := by
  induction n generalizing j with
  | zero =>
    intro l b hb
    rw [add_comm j]
    exact U.mul hb hx
  | succ n ih =>
    intro l b hb
    rw [step]
    apply Submodule.add_mem
    · exact ih ((homogeneous_succ U).mp hx l b hb)
    · rw [add_comm j]; exact homogeneous_smul U hb hx

/-- Homogeneous exactness of the augmented resolution before taking torsion. -/
theorem homogeneous_exact [CharP K 2] {n : ℕ} {j : ℤ} {x : I K R (n+1)}
    (hx : x ∈ homogeneous U (n+1) j) (hz : differential K R (n+1) x = 0) :
    ∃ y ∈ homogeneous U n j, differential K R n y = x := by
  refine ⟨atArg K R n x 1, ?_, ?_⟩
  · simpa only [add_zero] using (homogeneous_succ U).mp hx 0 1 U.one
  · have he := step K R n x 1
    rw [hz, at_zero, one_smul] at he
    exact add_right_cancel (he.symm.trans (twice K x).symm)

/-- Sections with support in the irrelevant ideal. -/
def torsion (n : ℕ) : Submodule K (I K R n) where
  carrier := {x | ∃ m : ℕ, ∀ a ∈ (irrelevant U)^m, a • x = 0}
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q, fun a ha => ?_⟩
    rw [smul_add, hp a (Ideal.pow_le_pow_right (by omega : p ≤ p+q) ha),
      hq a (Ideal.pow_le_pow_right (by omega : q ≤ p+q) ha), add_zero]
  smul_mem' := by
    rintro c x ⟨p,hp⟩
    refine ⟨p, fun a ha => ?_⟩
    rw [← IsScalarTower.algebraMap_smul R c x, smul_comm a (algebraMap K R c), hp a ha, smul_zero]

theorem torsion_d {n : ℕ} {x : I K R n} (hx : x ∈ torsion U n) :
    differential K R n x ∈ torsion U (n+1) := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p, fun a ha => by rw [← map_smul, hp a ha, map_zero]⟩

theorem torsion_smul {n : ℕ} {x : I K R n} (hx : x ∈ torsion U n) (a : R) :
    a • x ∈ torsion U n := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p, fun b hb => by rw [smul_comm b a, hp b hb, smul_zero]⟩

/-- Homogeneous cochains of the complex computing local cohomology. -/
def supported (n : ℕ) (j : ℤ) : Submodule K (I K R (n+1)) :=
  homogeneous U (n+1) j ⊓ torsion U (n+1)

theorem supported_d {n : ℕ} {j : ℤ} {x : I K R (n+1)} (hx : x ∈ supported U n j) :
    differential K R (n+1) x ∈ supported U (n+1) j :=
  ⟨homogeneous_d U hx.1, torsion_d U hx.2⟩

end
end CharTwo.Canonical
