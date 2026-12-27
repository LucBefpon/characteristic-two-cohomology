import PhaseTwo.DRefineTypes
import PhaseTwo.HeightConjugateDatum
import CharTwo.SymbolPairCoherence

/-! # Cartan data under a tower of algebraically closed extensions -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open _root_.PhaseTwo.HeightConjugate
variable {M L : Type} [Field M] [Field L] [Algebra K M] [Algebra K L]
    [IsAlgClosed M] [IsAlgClosed L] {F : (G.extendField M).Flag}
    {J : (G.extendField L).Flag}


theorem tower_equivalence [Algebra M L] [IsScalarTower K M L]
    (red : G.Reductive) (d : F.Data) (b : J.Data) :
    (∃ e : Node d ≃ Node b, ∀ i j, cartan b (e i) (e j) = cartan d i j) ∧
      (TypeAC d ↔ TypeAC b) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  let t := extendedData L (red.extendField M) d
  let h := (red.extendField M).extendField L
  let c := (G.towerIso M L).matching h J (extendedFlag L (red.extendField M) d)
  refine ⟨⟨nodes c b t,entries c b t⟩, ?_⟩
  refine Iff.trans ?_ (type_transport c b t (red.extendField L) h).symm
  let := (red.extendField M).domain
  let := h.domain
  obtain ⟨r,n⟩ := root_structure M _ (red.extendField M) F d
  obtain ⟨p,q⟩ := root_structure L _ h _ t
  rw [← rowBound_iff_typeAC (r.spaces n).support, ← rowBound_iff_typeAC (p.spaces q).support]
  rfl


end
end PhaseTwo.DRefine
