import SpinSymplecticWords
import SpinProductTorus

/-!
# Simple connectivity and semisimplicity for the concrete exceptional sources
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup
open Orthogonal (Slot Space vec polar mate e f polar_smul polar_vec polar_symm mate_mate)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ}

open PhaseTwo.DerivedCover
open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅)
attribute [local instance] tensor_finiteType Sp.finite

variable (K) [CharP K 2] [IsAlgClosed K]

theorem diagonal_test (n : ℕ) : DiagonalTest (torusMap K n) := by
  refine ⟨fun i => ⟨_,torusRead i⟩,torusCentral,?_⟩
  intro T _ _ t
  rcases subsingleton_or_nontrivial T with h|h
  · rw [trivial_point ((torusMap K n).hom T t)]
    exact Subgroup.one_mem _
  let := charP_of_injective_algebraMap (algebraMap K T).injective 2
  exact CoverAscent.map_mem (Sp.points K n T).symm.toMonoidHom (diagonal_word K t)

theorem symplectic_source (n : ℕ) : Semisimple (Sp.group K n) ∧ SimplyConnected (Sp.group K n) :=
  (diagonal_test K n).source (Sp.reductive K n)

theorem product_source : Semisimple (spin₄ K) ∧ SimplyConnected (spin₄ K) :=
  (paired_test _ (diagonal_test K 1)).source (redFour K)

#print axioms symplectic_source
#print axioms product_source

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
