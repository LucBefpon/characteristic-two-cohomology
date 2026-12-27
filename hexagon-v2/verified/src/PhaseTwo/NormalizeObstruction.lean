import PhaseTwo.NormalizeLevi
import PhaseTwo.NormalizeCone
import PhaseTwo.ParityThree
import PhaseTwo.D
import PhaseTwo.RepOrbitD

/-!
# Necessity of the moving Levi criterion for a normalized orbit contraction

The loop and threefold are normal tests. They both lift even when the
threefold takes values entirely in the boundary.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open Polynomial
open _root_.PhaseTwo.DefectGood
open scoped TensorProduct

variable [Algebra.FiniteType K B] {L : AffineGroup K B} {FL : L.Flag}
    {dL : FL.Data} {z : L.Point K} {ι : L.Hom G}

open CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Parity

theorem moving_of_contract (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hd : Negative dL) (hz : FL.Implements z dL.w₀.toLinearMap) (hi : z⁻¹ = z)
    {x : Null G} (hc : IsConj (expPoint red x).val (ι.point z))
    (h : A1Contractible K (orbit_normal red x)) : TypeACEtaleCover redL := by
  have hjoin : Loop.Joined ι := by
    intro p q hp hq
    obtain ⟨f,hf⟩ := levi_tests red redL hd hz hi hc p hp
    obtain ⟨g,hg⟩ := levi_tests red redL hd hz hi hc q hq
    obtain ⟨v,h₀,h₁⟩ := contract_paths (G := G) h (to_normal red x) f g
    exact ⟨v,h₀.trans (Point.ext hf),h₁.trans (Point.ext hg)⟩
  have he : ∀ (J : L.Flag) (b : J.Data), EtaleDerivedCover b := by
    intro J b
    obtain ⟨F,d,e,μ,hp⟩ := Loop.standard_face red redL hι b
    obtain ⟨rank,_⟩ := root_structure K L redL J b
    exact (etale_iff_saturated rank.support).mpr
      (hjoin.saturated red redL (Minor.homotopy_law red) hp)
  by_contra hfail
  obtain ⟨H,redH,hιH,_,_,hs,hsat⟩ := Criteria.small_if_failure redL he hfail
  obtain ⟨t⟩ := small_test redH hs hsat
  obtain ⟨t'⟩ := rational_test_of_levi redH redL hιH t
  obtain ⟨t'',ht⟩ := t'.extend_levis redL red hι
  have hn (i : Fin 2) : parameter K i ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) K) (Imperfect K))).mpr
      (MvPolynomial.X_ne_zero i)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (Imperfect K)) 2 (by decide)
  let := three_domain (hn 0) (hn 1)
  let := three_normal (hn 0) (hn 1)
  obtain ⟨f,hf⟩ := levi_tests red redL hd hz hi hc t'.x t'.involution
  exact rational_blocks_contraction t'' (to_normal red x) f (by rw [ht]; exact hf) h

theorem kernel_of_contract (red : G.Reductive) (x : Null G)
    (h : A1Contractible K (orbit_normal red x)) : FixesKernelAt red x := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,_,w,hn,hw,ho,_⟩ := exists_unobstructed red d x
  let H := moving_group F (expPoint red (tr x g)).val
  obtain ⟨redL,hι,_,FL,dL,_,u,hp,hu,_,hnL⟩ := moving_point red d (tr x g) hn
  let z := (expPoint redL u).val
  have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint redL u).property)
  have hc : IsConj (expPoint red x).val ((Hull.incl H).point z) := by
    refine isConj_iff.mpr ⟨g,?_⟩
    exact (expPoint_equivariant red g x).symm.trans
      ((congrArg (fun v => (expPoint red v).val) hu.symm).trans (expPoint_levi redL red _ hι u))
  have he := moving_of_contract red redL hι hp.negative hnL hi hc h
  obtain ⟨_,_,_,_,h2⟩ := moving_kernel_test red d (tr x g) hw ho hn
  exact (fixes_kernel_tr red x g).mp (h2.mpr he)

end
end PhaseTwo.Normalize
