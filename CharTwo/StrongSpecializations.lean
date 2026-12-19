import CharTwo.StrongRings
import CharTwo.FamilyTheorem

/-!
# The generic parameter and every rational point

Freeness over the parameter ring gives injectivity of its structure
map. At zero we use the self-Ext presentation, and at a nonzero point
the constant family presentation.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


open scoped TensorProduct

def atNonzero (c : K) (hc : c ≠ 0) :
    letI := point c
    K ⊗[Polynomial K] Rees K W ≃ₐ[K] R := by
  letI := point c
  letI : IsScalarTower K (Polynomial K) K :=
    IsScalarTower.of_algebraMap_eq fun k => (Polynomial.aeval_C c k).symm
  have hu : IsUnit (algebraMap (Polynomial K) K Polynomial.X) := by
    change IsUnit (Polynomial.aeval c Polynomial.X)
    rw [Polynomial.aeval_X]
    exact isUnit_iff_ne_zero.mpr hc
  exact (punctured K W K hu).symm.trans (Algebra.TensorProduct.lid K R)

theorem free_injective (B P : Type) [CommRing B] [CommRing P] [Algebra B P]
    [Nontrivial P] [Module.Free B P] : Function.Injective (algebraMap B P) :=
  FaithfulSMul.algebraMap_injective B P

end
end CharTwo.Family

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

open FRegular
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)


open Family
open scoped TensorProduct

include d red in
theorem rational_singularities (c : K) :
    letI := point c
    Singularities (K ⊗[Polynomial K] G.tateRees) := by
  by_cases h : c = 0
  · subst c
    exact Singularities.of_equiv red.tateAtZero.toRingEquiv (d.strong_ext red)
  exact Singularities.of_equiv (atNonzero K G.F c h).toRingEquiv (d.strong_rings red).2

omit [IsAlgClosed K] in
include red in
theorem parameter_injective : Function.Injective (algebraMap (Polynomial K) G.tateRees) := by
  let := ((theoremAFields K).at_group G red).tate_ring.domain
  let := red.tate_free
  exact free_injective _ _

end
end CharTwo.AffineGroup.Flag.Data
