import CharTwo.CanonicalGrading
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The graded dual of top local cohomology

The local cohomology in a given internal degree is the corresponding
cohomology of the torsion subcomplex. The incoming map is omitted in degree
zero. Multiplication on the graded dual is precomposition with multiplication
on local cohomology.
-/
namespace CharTwo.Canonical
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (U : IndexedAlgebra K R ℤ)

def cycles (n : ℕ) (j : ℤ) : Submodule K (I K R (n+1)) :=
  supported U n j ⊓ LinearMap.ker ((differential K R (n+1)).restrictScalars K)

theorem mem_cycles {n : ℕ} {j : ℤ} {x : I K R (n+1)} :
    x ∈ cycles U n j ↔ (x ∈ homogeneous U (n+1) j ∧ x ∈ torsion U (n+1)) ∧
      differential K R (n+1) x = 0 := Iff.rfl

def incoming (n : ℕ) (j : ℤ) : Submodule K (I K R n) :=
  if n = 0 then ⊥ else homogeneous U n j ⊓ torsion U n

theorem incoming_zero (j : ℤ) : incoming U 0 j = ⊥ := by rw [incoming, ite_eq_left rfl]

theorem incoming_succ (n : ℕ) (j : ℤ) : incoming U (n+1) j = supported U n j := by
  rw [incoming, ite_eq_right (Nat.succ_ne_zero _)]
  rfl

theorem incoming_cycle [CharP K 2] {n : ℕ} {j : ℤ} {x : I K R n}
    (hx : x ∈ incoming U n j) : differential K R n x ∈ cycles U n j := by
  constructor
  · cases n with
    | zero =>
      rw [incoming_zero, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact (supported U _ _).zero_mem
    | succ n =>
      rw [incoming_succ] at hx
      exact supported_d U hx
  · exact square K R n x

def boundaries (n : ℕ) (j : ℤ) : Submodule K (cycles U n j) :=
  ((incoming U n j).map ((differential K R n).restrictScalars K)).comap (cycles U n j).subtype

theorem mem_boundaries {n : ℕ} {j : ℤ} (x : cycles U n j) :
    x ∈ boundaries U n j ↔ ∃ y ∈ incoming U n j, differential K R n y = x.val := Iff.rfl

abbrev LocalCohomology (n : ℕ) (j : ℤ) := ↥(cycles U n j) ⧸ boundaries U n j

def cls (n : ℕ) (j : ℤ) : cycles U n j →ₗ[K] LocalCohomology U n j :=
  (boundaries U n j).mkQ

theorem cls_surjective (n : ℕ) (j : ℤ) : Function.Surjective (cls U n j) :=
  Submodule.mkQ_surjective _

theorem cls_zero_iff {n : ℕ} {j : ℤ} (x : cycles U n j) :
    cls U n j x = 0 ↔ ∃ y ∈ incoming U n j, differential K R n y = x.val :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_boundaries U x)

variable {U} {i j p : ℤ}

def cycleMul (n : ℕ) (a : U.space i) (e : i+j = p) :
    cycles U n j →ₗ[K] cycles U n p where
  toFun x := ⟨a.val • x.val, (mem_cycles U).mpr
    ⟨⟨e ▸ homogeneous_smul U a.property x.property.1.1, torsion_smul U x.property.1.2 a.val⟩, by
      rw [map_smul, ((mem_cycles U).mp x.property).2, smul_zero]⟩⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (by
    change a.val • c • x.val = c • a.val • x.val
    rw [← IsScalarTower.algebraMap_smul R c x.val,
      ← IsScalarTower.algebraMap_smul R c (a.val • x.val), smul_comm])

theorem incoming_smul {n : ℕ} {x : I K R n} (a : U.space i) (hx : x ∈ incoming U n j)
    (e : i+j = p) : a.val • x ∈ incoming U n p := by
  cases n with
  | zero =>
    rw [incoming_zero, Submodule.mem_bot] at hx
    rw [hx, smul_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [incoming_succ] at hx ⊢
    exact ⟨e ▸ homogeneous_smul U a.property hx.1, torsion_smul U hx.2 _⟩

def localMul (n : ℕ) (a : U.space i) (e : i+j = p) :
    LocalCohomology U n j →ₗ[K] LocalCohomology U n p :=
  (boundaries U n j).liftQ ((cls U n p).comp (cycleMul n a e)) (by
    intro x hx
    obtain ⟨y, hy, he⟩ := (mem_boundaries U x).mp hx
    apply (cls_zero_iff U _).mpr
    exact ⟨a.val • y, incoming_smul a hy e, by rw [map_smul, he]; rfl⟩)

theorem localMul_cls (n : ℕ) (a : U.space i) (e : i+j = p) (x : cycles U n j) :
    localMul n a e (cls U n j x) = cls U n p (cycleMul n a e x) := rfl

/-- The j-th graded piece of the canonical module for a ring of dimension D. -/
abbrev Omega (U : IndexedAlgebra K R ℤ) (D : ℕ) (j : ℤ) :=
  Module.Dual K (LocalCohomology U D (-j))

def omegaMul {D : ℕ} (a : U.space i) (w : Omega U D p) : Omega U D (i+p) :=
  w.comp (localMul D a (by omega : i + -(i+p) = -p))

theorem omegaMul_cls {D : ℕ} (a : U.space i) (w : Omega U D p)
    (x : cycles U D (-(i+p))) :
    omegaMul a w (cls U D _ x) = w (cls U D _ (cycleMul D a (by omega : i + -(i+p) = -p) x)) :=
  rfl

/-- The generator test ranges over all integer shifts, including the
vanishing in degrees below the proposed generator. -/
def Generates {D : ℕ} (w : Omega U D p) : Prop :=
  ∀ i : ℤ, Function.Bijective (fun a : U.space i => omegaMul a w)

end
end CharTwo.Canonical
