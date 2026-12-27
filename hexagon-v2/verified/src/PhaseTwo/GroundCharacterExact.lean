import PhaseTwo.GroundCharacterProject
import PhaseTwo.GroundCharacterIso

/-! # Exactness in each torus weight for finite stable pieces -/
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
open GroundFiltration
variable [Algebra.FiniteType K A] (hs : Matches F σ)
    (p : UpperField.Geometric X Y e) (d : F.Data)
    {D : Type} [CommRing D] [Algebra K D]
    {Z : G.frobeniusTwist.AlgebraAction D} {f : R →ₐ[K] D}
    {P : Submodule K R} {Q : Submodule K D}
    (hf : X.Equivariant Z f) (ht : X.rep.CoeffStable P) (he : P.map f.toLinearMap = Q)

include hs p d hf ht he

theorem mapped (a : F.P) :
    (P ⊓ space σ X a).map f.toLinearMap = Q ⊓ space σ Z a := by
  rw [← he]
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,map_weight hf hx.2⟩
  rintro ⟨⟨x,hx,rfl⟩,hw⟩
  let u := Dual.ofLin G.frobeniusTwist ((GroundFiltration.read K a).comp σ.pull.toLinearMap)
  refine ⟨project σ X.rep a x,⟨ht u _ hx,project_mem hs p d a x⟩,?_⟩
  change f (X.rep.action u x) = f x
  rw [← AlgebraAction.equivariant_action.mp hf]
  exact (by_dual σ Z a (f x)).symm.trans (fixed σ Z a hw)

theorem exact_rank (hp : Module.Finite K P) (hq : Module.Finite K Q) (a : F.P) :
    Module.finrank K ↥(P ⊓ space σ X a) =
      Module.finrank K ↥(P ⊓ LinearMap.ker f.toLinearMap ⊓ space σ X a) +
        Module.finrank K ↥(Q ⊓ space σ Z a) := by
  let := finite_intersection (Q := space σ X a) hp
  let := finite_intersection (Q := space σ Z a) hq
  let := finite_intersection (Q := space σ X a)
    (finite_intersection (Q := LinearMap.ker f.toLinearMap) hp)
  have h := f.toLinearMap.rank_map_add_rank_inf_ker (P ⊓ space σ X a)
  rw [mapped hs p d hf ht he,inf_right_comm,add_comm] at h
  apply Nat.cast_injective (R := Cardinal)
  rw [Nat.cast_add,Module.finrank_eq_rank,Module.finrank_eq_rank,Module.finrank_eq_rank]
  exact h.symm

theorem exact_char (hp : Module.Finite K P) (hq : Module.Finite K Q) :
    characterOf σ X P hp =
      characterOf σ X (P ⊓ LinearMap.ker f.toLinearMap) (finite_intersection hp) +
      characterOf σ Z Q hq := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  change (characterOf σ X P hp).coeff a = _ + _
  rw [coeff,exact_rank hs p d hf ht he hp hq,Nat.cast_add]
  rfl

end
end PhaseTwo.GroundCharacter
