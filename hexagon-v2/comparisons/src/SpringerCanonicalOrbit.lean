import SpringerCanonical
import SpringerOrbitPicard

/-!
# Canonical class at any compatible lift of a supplied open label

Use the double dual of the exterior power in the Krull dimension.
The Weyl vector equation and the tests on all scheme points uniquely
characterize this class. The compatibility witness is available in
SpringerOrbitPicard.prescribed for each cover and ambient flag datum.
-/
noncomputable section
namespace SpringerOrbitPicard
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open _root_.PhaseTwo.Derived _root_.PhaseTwo.Normalize _root_.PhaseTwo.Manuscript.Descent
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Labels
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AstraSprint.TheoremD CharTwo.PhaseTwo.AC
open SpringerAffine
open scoped Classical TensorProduct PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data} {q : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {red : G.Reductive} {x : Null G}
open SpringerDifferentials

theorem open_cell (red : G.Reductive) (hρ : SchemeCover ρ) {j : H.P →ₗ[ℤ] F.P}
    (h : Compatible ρ d q j) (x : Null G) {y : G.Point K} {v : H.P ≃ₗ[ℤ] H.P}
    (hy : H.Implements y v.toLinearMap) (ho : OpenCell H (expPoint red x).val y) :
    letI := (ManuscriptVolume.normal red x).target
    letI := (group_normalization red x).target
    Subsingleton (SheafClasses (ManuscriptVolume.S red x)) ∧
    ∃ (w : F.P ≃ₗ[ℤ] F.P) (U : Y.SubgroupEquations)
      (ϕ : SheafClasses (orbit_normal red x) ≃* U.scheme.Hom (splitTorus K 1)) (n : ℕ),
      (∀ a, j (v a) = w (j a)) ∧
      (∀ w' : F.P ≃ₗ[ℤ] F.P, (∀ a, j (v a) = w' (j a)) → w' = w) ∧
      (∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F w R) ∧
      ringKrullDim (orbit_normal red x) = ↑n ∧
      (∃! c : SheafClasses (orbit_normal red x), Represents K n c) ∧
      (∃! κ : F.P, (2 : ℤ) • κ = ∑ b ∈ q.roots, b) ∧
      ∀ κ : F.P, (2 : ℤ) • κ = (∑ b ∈ q.roots, b) →
        ∀ c : SheafClasses (orbit_normal red x), Represents K n c ↔
          ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
            (SpringerCharacterModel.units K R ((ϕ c).point z) : R) =
              (U.incl.point z).eval (F.T.charLift κ) := by
  let := (ManuscriptVolume.normal red x).target
  let := (group_normalization red x).target
  obtain ⟨w,hw,hu,hp,_⟩ := h.toAligned.picard red hρ h.restricts d q x hy ho
  obtain ⟨h₀,U,ϕ,hU,κ,ι,hι,L,⟨e⟩,hκ,hd,he⟩ := paired hp
  have hcan := realizes e
  have huniq (μ : F.P) (hm : (2 : ℤ) • μ = ∑ b ∈ q.roots, b) : μ = κ :=
    smul_right_injective F.P (show (2 : ℤ) ≠ 0 by decide) (hm.trans hκ.symm)
  refine ⟨h₀,w,U,ϕ,Fintype.card ι,hw,hu,hU,hd,
    ⟨sheafClass L,hcan,fun _ h' => SpringerDifferentials.unique h' hcan⟩,⟨κ,hκ,huniq⟩,?_⟩
  intro μ hm c
  rw [huniq μ hm]
  constructor
  · intro hc
    rw [SpringerDifferentials.unique hc hcan]
    exact he
  intro hc
  have heq : c = sheafClass L := by
    apply ϕ.injective
    apply Hom.generic_ext
    apply (SpringerCharacterModel.units K _).injective
    apply Units.ext
    exact (hc _ U.scheme.generic).trans (he _ U.scheme.generic).symm
  exact heq.symm ▸ hcan

#print axioms open_cell
end SpringerOrbitPicard
