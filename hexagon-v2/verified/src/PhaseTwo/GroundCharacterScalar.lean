import PhaseTwo.GroundCharacterSpace

/-! # Weight spaces on the relative twist from geometric untwisting -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S}
variable [CharP K 2] [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
variable (hs : Matches F σ)
include hs

theorem scalar_test {Z : (G.frobeniusTwist.extendField L).AlgebraAction S}
    (h : Scalar.Extends K L e)
    (he : ∀ x, Z.ρ (e x) = h.coactionMap (Relative.Twist K A) (X.ρ x))
    (b : F.P) (x : S) :
    x ∈ extendSpace h (space σ X b) ↔ ∀ t,
      Z.act ((G.relativeFrobenius.scalarExtension L).point (F.T.τ t)) x =
        (character b t : L)^2 • x := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  rw [extend_space σ h he,eigen_points sep]
  constructor
  · intro hx t
    have h := hx (squared K t)
    rwa [hs t,squared_eval] at h
  intro hx g
  obtain ⟨t,rfl⟩ := squared_surjective K g
  rw [hs t,squared_eval,hx t]

variable [Algebra.FiniteType K A] (p : UpperField.Geometric X Y e) (d : F.Data)

theorem geometric (b : F.P) (x : S) :
    x ∈ extendSpace p.scalar (space σ X b) ↔
      Untwist.of L S x ∈ d.schemeWeight p.ordinary.rep b := by
  rw [scalar_test hs p.scalar p.coaction,d.schemeWeight_eq,d.eig_iff]
  apply forall_congr'
  intro t
  rw [p.points,AlgebraAction.act_rep]
  exact (Y.untwist_weight p.smooth p.factors _ _ _).symm

theorem layer (P : Submodule K R) (b : F.P) :
    Untwist.sub (extendSpace p.scalar (P ⊓ space σ X b)) =
      Untwist.sub (extendSpace p.scalar P) ⊓ d.schemeWeight p.ordinary.rep b := by
  rw [extend_inter]
  apply Submodule.ext
  intro x
  obtain ⟨x,rfl⟩ := (Untwist.of L S).surjective x
  change (_ ∧ x ∈ extendSpace p.scalar (space σ X b)) ↔
    (_ ∧ Untwist.of L S x ∈ d.schemeWeight p.ordinary.rep b)
  rw [geometric hs p d]
  rfl

theorem rank (P : Submodule K R) {U : Submodule L (Untwist L S)}
    (hu : Untwist.sub (extendSpace p.scalar P) = U) (hf : Module.Finite L U) (b : F.P) :
    Module.finrank K ↥(P ⊓ space σ X b) =
      Module.finrank L ↥(U ⊓ d.schemeWeight p.ordinary.rep b) := by
  have hu' := layer hs p d P b
  rw [hu] at hu'
  have hf' : Module.Finite L ↥(U ⊓ d.schemeWeight p.ordinary.rep b) :=
    finite_intersection hf
  rw [← hu'] at hf' ⊢
  rw [Untwist.finrank]
  exact ABDimension.finrank_scalar (restrictSpace p.scalar _ _ rfl)

end
end PhaseTwo.GroundCharacter
