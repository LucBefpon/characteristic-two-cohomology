import PhaseTwo.GroundSectionModel

/-! # Rational weight projections by extracting coefficients of geometric projections -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
variable (p : Model d X Y e)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
  (hs : UpperField.Matches F σ)
open UpperField

variable [Algebra.FiniteType K A]

theorem eigen_cartan {a : F.P} {z : S}
    (hz : Untwist.of L S z ∈ d.weight p.geo.ordinary.rep a) :
    Eigen d a (p.E z) := by
  rintro _ ⟨t,rfl⟩ i g
  have he := ((d.eig_iff _).mp hz) t
  rw [AlgebraAction.act_rep] at he
  have h := (Y.untwist_weight p.geo.smooth p.geo.factors _ _ _).mp he
  rw [← p.translate,h,p.scalar,Subalgebra.coe_smul,
    AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact congrArg (· * (p.E z).val.coeff i g) (F.T.χ_apply a t).symm

include hs in
theorem eigen_torus (a : F.P) (z : S) :
    Untwist.of L S z ∈ d.weight p.geo.ordinary.rep a ↔
    (p.geo.action.alongHom (σ.scalarExtension L)).ρ z =
      z ⊗ₜ[L] ((1:L) ⊗ₜ[K] AddMonoidAlgebra.single a (1:K)) := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  rw [eigen_points sep,d.eig_iff]
  constructor
  · intro hx g
    obtain ⟨t,rfl⟩ := squared_surjective K g
    rw [hs t,squared_eval,p.geo.points]
    have he := hx t
    rw [AlgebraAction.act_rep] at he
    exact (Y.untwist_weight p.geo.smooth p.geo.factors _ _ _).mp he
  intro hx t
  have he := hx (squared K t)
  rw [hs t,squared_eval,p.geo.points] at he
  rw [AlgebraAction.act_rep]
  exact (Y.untwist_weight p.geo.smooth p.geo.factors _ _ _).mpr he

include hs in
theorem eigen_part_cartan (a : F.P) (z : S)
    (hz : Untwist.of L S z ∈ d.weight p.geo.ordinary.rep a) (u : L →ₗ[K] K) :
    Eigen d a (p.E (e (p.geo.scalar.part u z))) := by
  apply eigen_cartan
  apply (eigen_torus p hs _ _).mpr
  have he := HeightKernel.along_scalar p.geo.scalar p.geo.coaction σ
  rw [he,eigen_part p.geo.scalar he ((eigen_torus p hs a z).mp hz) u,
    p.geo.scalar.coactionMap_tmul]

end
end PhaseTwo.GroundSection
