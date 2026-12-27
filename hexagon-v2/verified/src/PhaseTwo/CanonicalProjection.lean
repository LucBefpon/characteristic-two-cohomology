import CharTwo.VertexDirectProjection

/-!
# Degree projection on the full coinduced resolution

Use the regular projection of `Canonical.Direct`, with the resolution
index explicit in the formulas used for extension and extraction.
It preserves each torsion bound, independently of finite support.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (t : Internal U) {m n : ℕ} {i j : ℤ}

abbrev proj (n : ℕ) (j : ℤ) : I K R n →ₗ[K] I K R n := Direct.project t n j

theorem proj_zero (j : ℤ) (x : R) : proj t 0 j x = t.proj j x :=
  Direct.project_zero t j x

theorem proj_at (n : ℕ) (j : ℤ) (x : I K R (n+1)) {i : ℤ} {a : R} (ha : a ∈ U.space i) :
    atArg K R n (proj t (n+1) j x) a = proj t n (j+i) (atArg K R n x a) :=
  Direct.project_at t j x (⟨a,ha⟩ : U.space i)

theorem proj_mem (n : ℕ) (j : ℤ) (x : I K R n) : proj t n j x ∈ homogeneous U n j :=
  Direct.project_mem t j x

theorem proj_fixed {x : I K R n} (hx : x ∈ homogeneous U n j) : proj t n j x = x :=
  Direct.project_fixed t hx

theorem proj_smul {a : R} (ha : a ∈ U.space i) (j : ℤ) (x : I K R n) :
    proj t n (i+j) (a • x) = a • proj t n j x := Direct.project_smul t ha j x

theorem proj_d (n : ℕ) (j : ℤ) (x : I K R n) :
    proj t (n+1) j (differential K R n x) = differential K R n (proj t n j x) :=
  Direct.project_d t j x

theorem proj_killed (j : ℤ) {x : I K R n} (hx : ∀ a ∈ (irrelevant U)^m, a • x = 0) :
    ∀ a ∈ (irrelevant U)^m, a • proj t n j x = 0 :=
  Direct.project_killed t hx j

theorem proj_torsion (j : ℤ) {x : I K R n} (hx : x ∈ torsion U n) :
    proj t n j x ∈ torsion U n := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,proj_killed t j hm⟩

theorem proj_supported (j : ℤ) {x : I K R (n+1)} (hx : x ∈ torsion U (n+1)) :
    proj t (n+1) j x ∈ supported U n j := ⟨proj_mem t _ _ _,proj_torsion t j hx⟩

end PhaseTwo.CanonicalField
