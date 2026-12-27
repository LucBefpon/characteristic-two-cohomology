import PhaseTwo.CartanDecomposition
import PhaseTwo.GaloisCommutant

/-!
# Invariance of the orbit decomposition under the relative Frobenius description

This is equality of the two concrete subalgebras of the endomorphism ring.
The resulting identification of the projections keeps their values unchanged.
-/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}

variable [CharP K 2] [Algebra.FiniteType K A] {U : G.frobeniusTwist.AlgebraAction R}
    (red : G.Reductive) (hf : X.Over U G.relativeFrobenius (AlgHom.id K R))

include red hf in
theorem endomorphisms_eq (J : ℤ → Submodule K R) :
    endomorphisms U J = endomorphisms X J := by
  ext T
  rw [mem_endomorphisms,mem_endomorphisms,twist_iff red.smooth hf]

namespace Chart
variable (u : Chart X J P d) {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ)
include hf

theorem relative_commutant :
    (u.system red hs).Commutant (endomorphisms U J) := by
  rw [endomorphisms_eq red hf]
  exact u.commutant red hs

variable [FiniteDimensional K E] [IsGalois K E]

theorem relative_minimal (T : Module.End K R) :
    GaloisBlock.System.Minimal (endomorphisms U J) T ↔
      ∃! a, T = (u.system red hs).projection a :=
  (u.system red hs).minimal_unique (u.relative_commutant red hf hs) T

theorem relative_projection (a : (u.system red hs).Index) :
    U.rep.Intertwines U.rep ((u.system red hs).projection a) :=
  (twist_iff red.smooth hf _).mpr (u.rational_projection red hs a)

theorem relative_stable (a : (u.system red hs).Index) :
    U.rep.CoeffStable ((u.system red hs).piece a) := by
  rintro v _ ⟨x,rfl⟩
  exact ⟨_,((Bar.FiniteGroup.intertwines_all _ _ _).mp
    (u.relative_projection red hf hs a) v x).symm⟩

def relativeEquiv (hf : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    (endomorphisms U J) ≃ₐ[K]
      (∀ a : (u.system red hs).Index, (u.system red hs).field ((u.system red hs).choose a)) :=
  (u.system red hs).fieldEquiv (u.relative_commutant red hf hs)

end Chart
end
end PhaseTwo.WeightBlock
