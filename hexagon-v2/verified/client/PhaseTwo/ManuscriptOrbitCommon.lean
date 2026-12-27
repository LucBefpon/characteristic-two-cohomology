import PhaseTwo.ManuscriptOrbitMinimum
import PhaseTwo.ManuscriptOrbitOrder
import PhaseTwo.CReviewAction

/-!
# A common orbit retaining a specified weight

The minimal inversion sets give conjugate normalizers in the two
closures. Detection on a highest line proves that the common orbit
retains the given weight. In particular the argument applies to two
distinct irreducible components of a reduced invariant union.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Interval PhaseTwo.Span PhaseTwo.Chart

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (red : G.Reductive)
    (u : d.UpperIso (G.cupUntwist red.smooth))

theorem on_le {x z : Null G} (ho : On red x (expPoint red z).val) :
    coneIdeal x ≤ coneIdeal z := by
  apply (inclusion_iff red x z).mpr
  intro b hb
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  have hz : groupRestrict red x a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  have he : groupRestrict red z a = 0 :=
    (group_zero red z a).mpr (fun g => on_iff.mp (ho.conj g) a hz)
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem retaining_normalizer (i : d.Λ) (x : Null G) (h : i ∈ lieWeights red u (coneIdeal x)) :
    ∃ n : G.Point K, On red x n ∧ ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements n w.toLinearMap ∧
      w i.val = -i.val ∧ ∀ a ∈ d.roots, w a ∈ d.roots ↔ Lattice.pair i.val (d.coroot a) = 0 := by
  obtain ⟨J,⟨hj,hx,_⟩,_⟩ := paired_face.{0} red d x
  rw [lie_weights_orbit,hx.survives u] at h
  obtain ⟨n,hc,_,ho,w,hn,_⟩ :=
    exists_open_normalizer red d (expPoint red x).val (expPoint red x).property
  apply minimal_on ((d.mem_Λ _).mp i.property).2 (On.orbit hc) hn
  rw [← mem_antiFixed,CReview.anti_eq_faceLattice hj hx hc ho hn]
  exact face_subset_faceLattice d J h

theorem detected_weight (i : d.Λ) (z : Null G) {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements (expPoint red z).val w.toLinearMap) (hw : w i.val = -i.val) :
    i ∈ lieWeights red u (coneIdeal z) := by
  obtain ⟨v,hv,hv'⟩ := detected_line red z ((d.mem_Λ _).mp i.property).2 hn
    ((invol_iff _).mp (expPoint red z).property) hw
  have h : lieU red z v.val ≠ 0 := by
    intro hz
    have he := congrArg (fun b : Untwist K (lieRing red z) => atRep z.property b.val.val) hz
    exact hv' (he.trans (map_zero (atRep z.property)))
  rw [lie_weights_orbit]
  change lieU red z (highestVec u i).val ≠ 0
  intro hz
  apply h
  rw [upperFixed_eq_smul_highestVec u (lam := i) (x := v) hv,Subalgebra.coe_smul,
    map_smul,hz,smul_zero]

theorem common_weight (i : d.Λ) (x y : Null G)
    (hx : i ∈ lieWeights red u (coneIdeal x)) (hy : i ∈ lieWeights red u (coneIdeal y)) :
    ∃ z : Null G, coneIdeal x ≤ coneIdeal z ∧ coneIdeal y ≤ coneIdeal z ∧
      i ∈ lieWeights red u (coneIdeal z) := by
  obtain ⟨n,hx',w,hn,hw,hs⟩ := retaining_normalizer red u i x hx
  obtain ⟨m,hy',v,hm,_,ht⟩ := retaining_normalizer red u i y hy
  have h : w = v := unique_signs red hn hm (fun a ha => (hs a ha).trans (ht a ha).symm)
  subst v
  have hc := conjugate_lifts red d hm hn ((invol_iff _).mp hy'.square) ((invol_iff _).mp hx'.square)
  have hny : On red y n := by
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    rw [← hg]
    exact hy'.conj g
  obtain ⟨z,hz⟩ := (expEquiv red).surjective ⟨n,hx'.square⟩
  have he : (expPoint red z).val = n := congrArg Subtype.val hz
  subst n
  exact ⟨z,on_le red hx',on_le red hny,detected_weight red u i z hn hw⟩

end PhaseTwo.ManuscriptOrbit
