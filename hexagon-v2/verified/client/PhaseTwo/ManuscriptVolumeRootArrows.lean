import PhaseTwo.ManuscriptVolumeRootOpen
import PhaseTwo.ManuscriptOrbitLieTorusTransfer

/-!
# The toral and additive kernels inside the stabilizer Lie algebra
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable (ι) (p : dL.RootGroups)
def axes (FL : L.Flag) : (Fin FL.rank → K) →ₗ[K] G.lie := ι.tangent.comp FL.T.orbitAxes

def rising : (↥dL.cascade → K) →ₗ[K] G.lie := ι.tangent.comp p.orbitPlus

variable {ι p}

theorem axes_zero (r : dL.CascadeParameters) (he : ∀ i, p.member i = r.root i) (ι : L.Hom G) :
    (dL.orbitAlpha K).ker.map (axes ι FL) ≤ (G.model.ad (ι.tangent r.X)).ker := by
  rintro _ ⟨v,hv,rfl⟩
  have hX : r.X = p.orbitSum := by simp only [p.orbitSum_eq,he,CascadeParameters.E,CascadeParameters.X]
  change G.model.ad (ι.tangent r.X) (ι.tangent (FL.T.orbitAxes v)) = 0
  rw [← tangent_bracket,hX,p.orbitSum_alpha dL.cascadeArrows,LinearMap.mem_ker.mp hv,
    map_zero,map_zero]

theorem rising_zero (hs : p.RootSpaces) (r : dL.CascadeParameters)
    (he : ∀ i, p.member i = r.root i) (ι : L.Hom G) :
    (dL.orbitPsi K).ker.map (rising ι p) ≤ (G.model.ad (ι.tangent r.X)).ker := by
  rintro _ ⟨v,hv,rfl⟩
  have hX : r.X = p.orbitSum := by simp only [p.orbitSum_eq,he,CascadeParameters.E,CascadeParameters.X]
  change G.model.ad (ι.tangent r.X) (ι.tangent (p.orbitPlus v)) = 0
  rw [← tangent_bracket,hX,p.orbitSum_psi hs dL.cascadeArrows,LinearMap.mem_ker.mp hv,
    map_zero,map_zero]

omit [Algebra.FiniteType K A] in
theorem rising_nil (hs : p.RootSpaces) (ι : L.Hom G) (u : ↥dL.cascade → K) :
    G.rsq (rising ι p u) = 0 := by
  suffices h : L.rsq (p.orbitPlus u) = 0 from (lieImage ι ⟨_,h⟩).property
  rw [← L.model_rsq,RootGroups.orbitPlus,Fintype.linearCombination_apply]
  suffices ∀ S : Finset ↥dL.cascade,
      L.model.squareMap (∑ i ∈ S, u i • (p.member i).plus.vector) = 0 from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h := L.model.squareMap_smul (0:K) (0:L.lie)
    simpa using h
  | @insert i s h ih =>
    rw [Finset.sum_insert h,L.model.squareMap_add,L.model.squareMap_smul,
      L.model_zero _ (p.member i).plus.vector_square,smul_zero,ih,zero_add,zero_add,map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hh : L.model.ad (p.member i).plus.vector (p.member j).plus.vector = 0 :=
      hs.support.no_mix i.property j.property
        (Subtype.val_injective.ne (show i ≠ j by rintro rfl; contradiction))
        (by decide : (1:ℤ) ≠ 0) (by decide : (1:ℤ) ≠ 0)
        (by rw [one_smul,one_smul]
            exact (p.member i).plus.vector_weight.ad (p.member j).plus.vector_weight)
    rw [map_smul,L.model.ad_symm,map_smul,L.model.ad_symm,hh,smul_zero,smul_zero]

end
end PhaseTwo.ManuscriptVolume
