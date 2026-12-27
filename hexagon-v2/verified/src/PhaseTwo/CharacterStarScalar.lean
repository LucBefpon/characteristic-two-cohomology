import PhaseTwo.CharacterStarRank
import PhaseTwo.NormalOrbitSpan
import PhaseTwo.GroundCharacterNabla
import PhaseTwo.GroundCharacterDef

/-! # Absolute multiplicities calculate the ordinary integral character -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
theorem finrank_subspace {E L M N : Type} [Field E] [Field L] [Algebra E L]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module L N]
    (f : N ≃ₗ[L] L ⊗[E] M) (T : Submodule E M) (U : Submodule L N)
    (h : ∀ x, x ∈ U ↔ f x ∈ T.baseChange L) :
    Module.finrank E T = Module.finrank L U := by
  refine ABDimension.finrank_scalar (ABDimension.restrict_base f.symm T U ?_)
  apply Submodule.ext
  intro x
  rw [h]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact fun hx => ⟨_,hx,LinearEquiv.symm_apply_apply _ _⟩

variable {K A M E L S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    [Field E] [Algebra K E] [CharP E 2] [CommRing S] [Algebra E S]
    [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {V : H.frobeniusTwist.Representation M} {Y : (H.extendField E).frobeniusTwist.AlgebraAction S}
    {P : Submodule K M} {Q : Submodule E S} {r : H.Smooth}
    (p : Isotypic.Change (baseIso (G := H) E r) V Y.rep)
    (h : (P.baseChange E).map p.e.toLinearMap = Q)

include h in
theorem transported (x : L ⊗[K] M) :
    x ∈ P.baseChange L ↔ layerIso p L x ∈ Q.baseChange L := by
  obtain ⟨z,rfl⟩ := (TensorProduct.AlgebraTensorModule.cancelBaseChange K E L L M).surjective x
  rw [← NormalOrbit.Grouped.rise_base (E := E),rise_cancel,layerIso_cancel,
    GaloisProjection.submodule_iff,GaloisProjection.submodule_iff,← h]
  apply forall_congr'
  intro u
  have he : p.e (CharTwo.slice u z) =
      CharTwo.slice u (p.e.toLinearMap.baseChange L z) := CharTwo.slice_natural u _ _
  rw [← he]
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  rintro ⟨y,hy,hy'⟩
  exact (p.e.injective hy') ▸ hy

variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

omit [Algebra.FiniteType K A] [CharP K 2] [Algebra K L] [IsScalarTower K E L] in
include hs in
theorem torus (Y : (H.extendField E).frobeniusTwist.AlgebraAction S)
    (a : F.P) (x : L ⊗[E] S) :
    x ∈ (GroundCharacter.space ρ Y a).baseChange L ↔ Weight Y.rep F a x := by
  rw [← GroundCharacter.original,GroundCharacter.scalar_test hs _ (action_scalar L Y),Weight]
  apply forall_congr'
  intro t
  rw [← AlgebraAction.act_rep,scalar_points,Hom.scalarExtension_point]
  rfl

include h hs

theorem space_iff (a : F.P) (x : L ⊗[K] M) :
    x ∈ eigenspace V P F a ↔
      layerIso p L x ∈ (Q ⊓ GroundCharacter.space ρ Y a).baseChange L := by
  rw [GroundCharacter.base_inter,Submodule.mem_inf,torus hs,mem_iff,transported p h,full_iff p]

theorem multiplicity (a : F.P) :
    Module.finrank E ↥(Q ⊓ GroundCharacter.space ρ Y a) =
      Module.finrank L (eigenspace V P F a) :=
  finrank_subspace (layerIso p L) (Q ⊓ GroundCharacter.space ρ Y a)
    (eigenspace V P F a) (space_iff p h hs a)

theorem coefficient (hf : Module.Finite E Q) (a : F.P) :
    (GroundCharacter.characterOf ρ Y Q hf).coeff a =
      (Module.finrank L (eigenspace V P F a) : ℤ) := by
  rw [GroundCharacter.coeff,multiplicity p h hs]

end
end PhaseTwo.CharacterStar
