import TargetBridgeOpenRinged
import QuotAtlasSpaceAction

/-! The action in the target square and the action returned by the
quotient package are the same RingedMap, not only equal on points. -/
namespace TargetBridge.OpenProduct
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open Char2Atlas QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {K R A : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {U : Set R} {j : R →ₐ[K] A} {J : G.SubgroupEquations}

theorem action_eq (h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U))
    {E Q : Type} [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra (R ⊗[K] A) Q]
    [IsScalarTower K (R ⊗[K] A) Q] [IsFractionRing (R ⊗[K] A) Q]
    (F : RingedMap (openRings K E U) (openRings K Q (overGroup G U)))
    (hf : ∀ r, F.app ⊤ (openCoord K E U r) = openCoord K Q (overGroup G U) (X.ρ r)) :
    F = openRinged E Q (action X h) := by
  have hF : Gives F ((IsScalarTower.toAlgHom K (R ⊗[K] A) Q).comp X.ρ) := by
    intro x r
    exact congrFun (congrArg Subtype.val (hf r)) ⟨x,trivial⟩
  exact hF.unique (openMap_gives E Q X.ρ _)

theorem space_action_iff (s : SpaceAction J X j) :
    let U := charts j
    let V := overGroup G U
    ∃ (h : comap X.ρ.toRingHom ⁻¹' locus U = locus V)
      (hc : Covers j U) (m : Homogeneous J (parameter G hc)),
    ∀ (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
      [Field Q] [Algebra K Q] [Algebra (R ⊗[K] A) Q]
      [IsScalarTower K (R ⊗[K] A) Q] [IsFractionRing (R ⊗[K] A) Q]
      (F : RingedMap (openRings K E U) (openRings K Q V)),
      toTests F = rightAction m ↔ F = openRinged E Q (action X h) := by
  intro U V
  obtain ⟨_,h,hc,m,hall⟩ := s
  refine ⟨h,hc,m,?_⟩
  intro E Q _ _ _ _ _ _ _ _ _ _ F
  obtain ⟨e,t,he,ht,F₀,⟨hf,hρ,_⟩,_⟩ := hall E Q
  have eq : F₀ = openRinged E Q (action X h) := by
    apply action_eq
    intro r
    exact (congrArg (F₀.app ⊤) (DFunLike.congr_fun he r).symm).trans
      ((hρ r).trans (DFunLike.congr_fun ht (X.ρ r)))
  exact ⟨fun x => (toTests_injective (x.trans hf.symm)).trans eq,
    fun x => (congrArg toTests (x.trans eq.symm)).trans hf⟩

#print axioms action_eq
#print axioms space_action_iff

end
end TargetBridge.OpenProduct
