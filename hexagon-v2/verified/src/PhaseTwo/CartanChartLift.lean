import PhaseTwo.CartanChart
import PhaseTwo.HeightCartanBase
import PhaseTwo.FrobeniusActionComparison

/-! # Transfer of section coordinates along a specified scalar extension -/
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
open CohomologyHeight HeightField FrobeniusAction

namespace Chart
variable {S : Type} [CommRing S] [Algebra E S] {e : R →+* S}
    {Y : (G.extendField E).AlgebraAction S}
    {V : (G.extendField E).frobeniusTwist.AlgebraAction S}
    {U : ℤ → Submodule E S} {Q : ℕ → Submodule E S}
    (b : Scalar.Extends K E e) (hy : ∀ x, Y.ρ (e x) = b.coactionMap A (X.ρ x))
    (hv : Y.Over V (G.extendField E).relativeFrobenius (AlgHom.id E S))
    (hj : ∀ m, extendSpace b (J m) = U m) (hq : ∀ q, extendSpace b (P q) = Q q)
    (p : Isomorphism d V U Q)

def lift : Chart X J P d where
  twist := V.alongEquiv b.equiv
  factor := along_factor b.equiv (rational_base b hy).forward hv
  iso := p.pull (rationalIso_of_equivariant (V.alongEquiv_equivariant b.equiv))
    (fun m => mem_tensor b (hj m)) (fun q => mem_tensor b (hq q))

theorem lift_apply (x : E ⊗[K] R) :
    (lift b hy hv hj hq p).iso.equiv x = p.equiv (b.equiv x) := rfl

theorem lift_one (x : R) :
    (lift b hy hv hj hq p).iso.equiv ((1:E) ⊗ₜ[K] x) = p.equiv (e x) := by
  rw [lift_apply,b.equiv_one]

end Chart
end
end PhaseTwo.WeightBlock
