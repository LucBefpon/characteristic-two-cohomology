import PhaseTwo.AutoLift
import PhaseTwo.CharacterStarFixed
import PhaseTwo.CartanStarOrbit

/-! # An action on the entire lattice through the automorphisms of the splitting field -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open HeightConjugate CartanStar
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A E L : Type} [Field K] [CommRing A] [Algebra K A] {H : AffineGroup K A}
    [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
variable [Algebra.FiniteType K A] [CharP E 2] [CharP L 2] [IsAlgClosed L] (red : H.Reductive)
    {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

def liftTo (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] (τ : E ≃ₐ[K] E) : L ≃ₐ[K] L :=
  (AutoLift.exists_lift L τ).choose

omit [CharP E 2] [CharP L 2] in
theorem liftTo_apply (τ : E ≃ₐ[K] E) (x : E) :
    liftTo L τ (algebraMap E L x) = algebraMap E L (τ x) :=
  (AutoLift.exists_lift L τ).choose_spec x

include hs in
theorem lifted_one : based red F (liftTo L (1 : E ≃ₐ[K] E)) = 1 :=
  fixed_lattice (liftTo_apply 1) red hs

include hs in
theorem lifted_mul (τ γ : E ≃ₐ[K] E) :
    based red F (liftTo L (τ * γ)) = based red F (liftTo L τ) * based red F (liftTo L γ) := by
  have h : ∀ x : E, liftTo L (τ * γ) (algebraMap E L x) =
      (liftTo L τ * liftTo L γ) (algebraMap E L x) := by
    intro x
    rw [liftTo_apply,AlgEquiv.mul_apply,AlgEquiv.mul_apply,liftTo_apply,liftTo_apply]
  rw [same_lattice red hs h]
  exact LinearEquiv.ext (based_mul red F _ _)

/-- This action needs no algebraicity of the comparison field. -/
def onLattice (hs : UpperField.Matches F ρ) : (E ≃ₐ[K] E) →* (F.P ≃ₗ[ℤ] F.P) where
  toFun τ := based red F (liftTo L τ)
  map_one' := lifted_one red hs
  map_mul' := lifted_mul red hs

theorem onLattice_of_lift {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h : ∀ x : E, σ (algebraMap E L x) = algebraMap E L (τ x)) :
    onLattice red hs τ = based red F σ :=
  same_lattice red hs (fun x => (liftTo_apply τ x).trans (h x).symm)

theorem factor [Normal K E] :
    CartanStar.action red F = (onLattice red hs).comp (AlgEquiv.restrictNormalHom E) := by
  apply MonoidHom.ext
  intro σ
  exact (onLattice_of_lift red hs (τ := σ.restrictNormal E)
    (σ := σ) (fun x => (σ.restrictNormal_commutes E x).symm)).symm

theorem unique [Normal K E] (a : (E ≃ₐ[K] E) →* (F.P ≃ₗ[ℤ] F.P))
    (ha : CartanStar.action red F = a.comp (AlgEquiv.restrictNormalHom E)) :
    a = onLattice red hs := by
  apply MonoidHom.ext
  intro τ
  obtain ⟨σ,rfl⟩ := AutoLift.onto (L := L) τ
  exact DFunLike.congr_fun (ha.symm.trans (factor red hs)) σ

theorem onLattice_move {R : Type} [CommRing R] [Algebra K R] {X : H.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R} {d : F.Data}
    (u : WeightBlock.Chart X J P d) (τ : E ≃ₐ[K] E) (i : d.Λ) :
    onLattice red hs τ i.val = ((u.system red hs).move τ i).val :=
  based_move u red hs (liftTo_apply τ) i

end
end PhaseTwo.CharacterStar
