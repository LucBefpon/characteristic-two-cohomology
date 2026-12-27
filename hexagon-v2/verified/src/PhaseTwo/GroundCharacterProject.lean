import PhaseTwo.GroundCharacterScalar
import PhaseTwo.GroundCharacterDef
import PhaseTwo.GroundFiltrationProjection
import PhaseTwo.GroundFiltrationAlgebra

/-! # Weight projectors over a possibly finite split field -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
open GroundFiltration

theorem by_dual [CharP K 2] {r : ℕ} (σ : (splitTorus K r).Hom G.frobeniusTwist)
    (X : G.frobeniusTwist.AlgebraAction R) (a : Lattice r) (x : R) :
    projection σ X a x = project σ X.rep a x := by
  let u := Dual.ofLin (splitTorus K r) (GroundFiltration.read K a)
  change (X.alongHom σ).rep.action u x = _
  rw [AlgebraAction.alongHom_action]
  rfl

variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S}
variable [CharP K 2] [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {X : G.frobeniusTwist.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
variable (hs : Matches F σ) [Algebra.FiniteType K A]
    (p : UpperField.Geometric X Y e) (d : F.Data)

include hs p d in
theorem project_mem (a : F.P) (x : R) :
    project σ X.rep a x ∈ space σ X a := by
  rw [← mem_ground_extend p.scalar,geometric hs p d,d.schemeWeight_eq]
  let u := algebraForm p
  have h (y : R) : u.e (Untwist.of L S (e y)) = (1:L) ⊗ₜ[K] y := by
    change p.scalar.equiv.symm (e y) = _
    rw [← p.scalar.equiv_one,AlgEquiv.symm_apply_apply]
  have he : Untwist.of L S (e (project σ X.rep a x)) =
      (d.split p.ordinary.rep).proj a (u.e.symm (1 ⊗ₜ[K] x)) := by
    apply u.e.injective
    rw [h,u.project_ground hs d]
  rw [he]
  exact (d.split p.ordinary.rep).weight_proj _ _

end
end PhaseTwo.GroundCharacter
