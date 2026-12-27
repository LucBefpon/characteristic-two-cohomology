import PhaseTwo.CharacterStarAlgebra
import PhaseTwo.GroundCharacterKernels
import PhaseTwo.GaloisLayerStable
import PhaseTwo.IsotypicAlong

/-! # Cohomology and kernels of restriction for any homomorphism -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} (redH : H.Reductive) (ι : H.Hom G)
    (red : G.Reductive)

omit [Algebra.FiniteType K A] in
theorem source_stable (q : ℕ) :
    ((derived red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (G.FirstExtq q) := by
  intro v x hx
  rw [AlgebraAction.alongHom_action]
  exact GaloisFiltration.derived_stable red q _ _ hx

include redH in
theorem kernel_stable (q : ℕ) :
    ((derived red.smooth).alongHom ι.frobeniusTwist).rep.CoeffStable (extKernel ι q) := by
  rw [extKernel,inf_comm]
  apply GaloisLayer.joint_stable redH ι (derived_factor (G := G) red.smooth) ι.ext_over
  intro v x hx
  rw [AlgebraAction.alongHom_action]
  exact degree_action red.smooth hx _

theorem kernel_extends (E : Type) [Field E] [Algebra K E] [CharP E 2] (q : ℕ) :
    extendSpace (G.scalarExt_extends E) (extKernel ι q) = extKernel (ι.scalarExtension E) q := by
  rw [extKernel,extKernel,extend_inter,extend_kernel
    (G.scalarExt_extends E) (H.scalarExt_extends E) (ι.scalarExt_natural E)]
  exact congrArg (fun R => R ⊓ _) (G.extendExt_degree E q)

variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)
include hs

theorem target (q : ℕ) :
    Realizes (derived (G := H) redH.smooth).rep (H.FirstExtq q) F (GroundCharacter.extChar (redH.extendField E) ρ q) :=
  realize redH.smooth (H.scalarExt_extends E) (derived_change (G := H) E redH.smooth) hs
    (GaloisFiltration.derived_stable redH q) (H.extendExt_degree E q) _

include redH

theorem source (q : ℕ) :
    Realizes ((derived red.smooth).alongHom ι.frobeniusTwist).rep (G.FirstExtq q) F
      (GroundCharacter.extChar (red.extendField E) ((ι.scalarExtension E).frobeniusTwist.comp ρ) q) := by
  rw [GroundCharacter.extChar,along_character]
  exact realize redH.smooth (G.scalarExt_extends E)
    (Isotypic.changed_along redH ι (G.scalarExt_extends E) (derived_factor (G := G) red.smooth)
      (derived_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarExt_coaction E))
    hs (source_stable ι red q) (G.extendExt_degree E q) _

theorem kernel (q : ℕ) :
    Realizes ((derived red.smooth).alongHom ι.frobeniusTwist).rep (extKernel ι q) F
      (extKernelChar (red.extendField E) ρ (ι.scalarExtension E) q) :=
  realize redH.smooth (G.scalarExt_extends E)
    (Isotypic.changed_along redH ι (G.scalarExt_extends E) (derived_factor (G := G) red.smooth)
      (derived_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarExt_coaction E))
    hs (kernel_stable redH ι red q) (kernel_extends ι E q) _

end
end PhaseTwo.CharacterStar
