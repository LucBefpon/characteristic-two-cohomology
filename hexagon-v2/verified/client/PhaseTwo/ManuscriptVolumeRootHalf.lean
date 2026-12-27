import PhaseTwo.ManuscriptVolumeOrbit
import PhaseTwo.ManuscriptGorensteinRoots
import PhaseTwo.ManuscriptOrbitDegree
import PhaseTwo.ManuscriptEarlyElevenDescent

/-!
# The canonical weight belongs to the integral cascade span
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

theorem even_pair (hs : d.RootSupport) (hd : d.NoDouble) {a : F.P} (ha : a ∈ d.roots) :
    ∃ z : ℤ, pair (∑ α ∈ d.roots, α) (d.coroot a) = 2*z := by
  by_cases hh : a ∈ simpleRoots d.roots
  · exact ⟨1,by rw [pair_sum_roots_simple hs hd hh,mul_one]⟩
  obtain ⟨b,hb,hp⟩ := Manuscript.Parabolic.lower hs ha
  have hb' := (mem_simpleRoots.mp hb).1
  have hr := hs.simple_reflects hd hb ha (by intro h;exact hh (h ▸ hb))
  obtain ⟨z,hz⟩ := even_pair hs hd hr
  rw [pair_coroot_reflection hb' ha hr,pair_sum_roots_simple hs hd hb] at hz
  exact ⟨z + pair b (d.coroot a),by omega⟩
termination_by (d.height a).toNat
decreasing_by exact Manuscript.Parabolic.descends hs hb ha hp

theorem delta_span (hs : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (r : d.Representative) (hj : OppositionStable d J)
    (hw : ∀ a, w a = d.w₀ (w_J hs hj.1 a)) (hc : InvolutionCascade d w P) :
    deltaFace d J ∈ Submodule.span ℤ (P : Set F.P) := by
  let S := ∑ α ∈ d.roots, α
  have he : (2 : ℤ) • deltaFace d J = S - w S := by
    rw [hw]
    exact (deltaFace_eq_one_sub_w_rho hs o r hj).1
  have ex (a : F.P) : ∃ z : ℤ, a ∈ P → pair S (d.coroot a) = 2*z := by
    by_cases ha : a ∈ P
    · obtain ⟨z,hz⟩ := even_pair hs hd (hc.sub ha)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose z hz using ex
  have hh : deltaFace d J = ∑ a ∈ P, z a • a := by
    apply smul_right_injective F.P (show (2:ℤ) ≠ 0 by decide)
    dsimp only
    rw [he,hc.expand,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hz a ha,mul_smul]
  rw [hh]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)

end
end PhaseTwo.ManuscriptVolume
