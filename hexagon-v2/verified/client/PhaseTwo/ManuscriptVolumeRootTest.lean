import PhaseTwo.ManuscriptVolumeRootCharacter
import PhaseTwo.ManuscriptVolumeRootSpan
import PhaseTwo.ManuscriptOrbitCharacterTest

/-!
# The character test at the Lie representative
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

theorem lie_test (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (y : Null G) {b : G.Point K}
    (ht : b ∈ Subgroup.centralizer (fixed_torus F n : Set (G.Point K)))
    (he : localAd b y.val = (psiPoint red ⟨n,hi⟩).val) :
    Trivial (stab red y) (fixed_torus F n) := by
  have hh (g : G.Point K) : (AffineGroup.conjugate b).point g ∈ stab red y ↔ g ∈ central n := by
    rw [stab,mem_cone_stabilizer_iff,← fixes_psi red hi,← he,conjugate_at]
    have h : localAd b (localAd (b⁻¹*g*b) y.val) = localAd b y.val ↔
        localAd (b⁻¹*g*b) y.val = y.val := (localAdEquiv b).injective.eq_iff
    rw [← localAd_mul,← mul_assoc b (b⁻¹*g) b,mul_inv_cancel_left,localAd_mul] at h
    exact h.symm
  intro a hm hk g hg
  have ha : ∀ u ∈ central n, u.eval ((AffineGroup.conjugate b).pull a) = 1 := by
    apply character_test red d hn hi ho
    · intro u hu v hv
      rw [← Hom.point_eval,← Hom.point_eval,← Hom.point_eval,map_mul]
      exact hm _ ((hh _).mpr hu) _ ((hh _).mpr hv)
    intro u hu
    rw [← Hom.point_eval,conjugate_at,mul_assoc,ht u hu,inv_mul_cancel_left]
    exact hk u hu
  have h : (AffineGroup.conjugate b).point (b*g*b⁻¹) = g := by rw [conjugate_at]; group
  have hv := ha (b*g*b⁻¹) ((hh _).mp (h.symm ▸ hg))
  rwa [← Hom.point_eval,h] at hv

theorem test_cascade (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hl : (ι.point (R := K)).range ≤ moving_group F n) (h : RootPosition d ι dL e w)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (r : dL.CascadeParameters) :
    Trivial (stab red (lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩)) (fixed_torus F n) := by
  obtain ⟨b,hb,he⟩ := match_levi red redL hι h hn hi r
  exact lie_test red d hn hi ho _ (neutral_le _ (hl hb.2)) he

end
end PhaseTwo.ManuscriptVolume
