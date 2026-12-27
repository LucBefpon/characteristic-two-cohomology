import PhaseTwo.ManuscriptOrbitDoubleRows
import PhaseTwo.RepCFaceSplit

/-!
# Order in each height quotient of the group closure
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep
open CharTwo.Extension.TangentAndRees.HeightFiltration


variable {e : lieRing red x ≃ₐ[K] groupRing red x}
    {u : d.UpperIso (G.cupUntwist red.smooth)} {v : d.HeightIso (G.cupUntwist red.smooth)}

theorem split_row (a : PairedFaceActions red x J u v) (he : RestrictedSplitting red x e)
    (m : ℤ) (b : Untwist K (lieRing red x)) (hb : b ∈ d.W (lie red x).rep m)
    (hc : twistEquiv e b ∈ d.W (group red x).rep m) :
    a.groupRows.equiv (d.leading (group red x) m (twistEquiv e b) hc) =
      a.lieRows.equiv (d.leading (lie red x) m b hb) := by
  have h := grRes_term (d := d) (splitting_untwist he) m ⟨b,hb⟩
  rw [(split_face_height a he).2.2] at h
  exact (congrArg a.groupRows.equiv h.symm).trans (a.groupRows.equiv.apply_symm_apply _)

theorem split_mem (he : RestrictedSplitting red x e) (m : ℤ)
    (b : Untwist K (lieRing red x)) :
    twistEquiv e b ∈ d.W (group red x).rep m ↔ b ∈ d.W (lie red x).rep m := by
  refine ⟨fun hb => ?_,(splitting_untwist he).map_W⟩
  rw [←(twistEquiv e).symm_apply_apply b]
  apply (d.split (group red x).rep).level_map (d.split (lie red x).rep)
    (twistEquiv e).symm.toLinearMap _ hb
  intro g a
  apply (twistEquiv e).injective
  change twistEquiv e ((twistEquiv e).symm _) =
    twistEquiv e ((lie red x).rep.onPoints g ((twistEquiv e).symm a))
  rw [equivariant he,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

theorem row_cutoff (a : PairedFaceActions red x J u v) (hd : Matching a.lieRows)
    (he : RestrictedSplitting red x e) (m : ℤ) (q : ℕ) (c : cartanFace d J) :
    (∃ (b : Untwist K (groupRing red x)) (hb : b ∈ d.W (group red x).rep m),
      b.val ∈ orderAtOne red x q ∧ a.groupRows.equiv (d.leading (group red x) m b hb) = c) ↔
    ∀ i : face d J, c.val.coeff i ≠ 0 → d.height i.val = m ∧ q ≤ d.degree i.val := by
  rw [←lie_cutoff hd m q c]
  constructor
  · rintro ⟨b,hb,hq,hc⟩
    obtain ⟨t,rfl⟩ := (twistEquiv e).surjective b
    have ht := (split_mem he m t).mp hb
    rw [←inverse_order he,NatGrading.apply_mem_inducedFilt_iff] at hq
    exact ⟨t,ht,hq,(split_row a he m t ht hb).symm.trans hc⟩
  rintro ⟨t,ht,hq,hc⟩
  have hb := (split_mem (d := d) he m t).mpr ht
  refine ⟨_,hb,?_,(split_row a he m t ht hb).trans hc⟩
  rw [←inverse_order he,NatGrading.apply_mem_inducedFilt_iff]
  exact hq

end PhaseTwo.ManuscriptOrbit.Double
