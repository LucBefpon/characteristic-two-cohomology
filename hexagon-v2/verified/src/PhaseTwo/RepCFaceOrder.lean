import PhaseTwo.RepCFaceDetection
import PhaseTwo.RepCFaceNatural
import PhaseTwo.SliceIncidence
import PhaseTwo.IntervalLift

/-!
# The face determines the orbit closure and reflects its order

The common face fixes the torus stabilizer at an open representative.
Inclusion in another face forces the corresponding representative to lie
in the moving Levi on that side. The entire square-zero locus there is
contained in the larger orbit closure.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P}

open CharTwo.Extension
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
universe u

open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice

variable {x y : Null G} {L : Finset F.P}

theorem face_support (red : G.Reductive) (d : F.Data)
    (u : d.UpperIso (G.cupUntwist red.smooth))
    (h : survivingWeights u (lieU red y) ⊆ survivingWeights u (lieU red x)) :
    y.val ∈ Span.closure x := by
  obtain ⟨g,ho,w,hn,hi,hw,hs⟩ := exists_open_pair red d x
  obtain ⟨b,hb,ht⟩ := exists_detected red d y
  have hx := character_stabilizer (red := red) d (borel_dense red d _ ho)
    (torus_detected red d _ hn hi hw hs) u
  have hy := character_stabilizer (red := red) d hb ht u
  obtain ⟨s,π,hπ,p⟩ := plus_exists hn (expPoint red (tr x g)).property
  have hl : (tr y b).val ∈ subgroupLie (transverse (subtorus F.T hπ)) := by
    apply central_of_ad red
    intro t
    have hmem : (subtorus F.T hπ).τ t ∈ fixed_torus F (expPoint red (tr x g)).val :=
      p.fixed ▸ (show (subtorus F.T hπ).τ t ∈ (subtorus F.T hπ).τ.range from ⟨t,rfl⟩)
    obtain ⟨a,ha⟩ := hmem.1
    have hf : localAd (F.T.τ a) (tr x g).val = (tr x g).val := by
      rw [ha]
      have e := Subgroup.mem_centralizer_singleton_iff.mp hmem.2
      have he : (subtorus F.T hπ).τ t * (expPoint red (tr x g)).val * ((subtorus F.T hπ).τ t)⁻¹ =
          (1 : G.Point K) * (expPoint red (tr x g)).val * 1⁻¹ := by
        rw [e.eq,mul_inv_cancel_right,one_mul,inv_one,mul_one]
      exact (congrArg Subtype.val (tr_pair red (tr x g) he)).trans (localAd_one _)
    rw [← ha]
    apply (hy a).mpr
    intro i hi
    apply (hx a).mp hf i
    rw [← survive_quotients u (untwist_tr red x g)]
    rw [← survive_quotients u (untwist_tr red y b)] at hi
    exact h hi
  have hh : IsConj (expPoint red x).val (expPoint red (tr x g)).val :=
    isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩
  have hm := supported_closure red d hh hn p _ hl (tr y b).property
  obtain ⟨l,hl'⟩ := (Span.mem_closure _ _).mp hm
  have hm' : (tr (tr y b) b⁻¹).val ∈ Span.closure x :=
    (Span.mem_closure _ _).mpr ⟨_,lie_mark red b⁻¹ hl'⟩
  change localAd b⁻¹ (localAd b y.val) ∈ Span.closure x at hm'
  rwa [← localAd_mul,inv_mul_cancel,localAd_one] at hm'

theorem face_order (red : G.Reductive)
    (a : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (b : FaceConclusion.{u} red d L (lieAct red y) (lieU red y)) :
    coneIdeal x ≤ coneIdeal y ↔ FaceData.face d L ≤ FaceData.face d J := by
  refine ⟨fun h => nested_face red h a b,fun h => (on_lie_ideal red x y).mp ?_⟩
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  exact face_support red d u fun i hi => (a.survives u i).mpr (h ((b.survives u i).mp hi))

theorem group_face_order (red : G.Reductive)
    (a : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (b : FaceConclusion.{u} red d L (lieAct red y) (lieU red y)) :
    groupIdeal red x ≤ groupIdeal red y ↔ FaceData.face d L ≤ FaceData.face d J :=
  (inclusion_iff red x y).symm.trans (face_order red a b)


end PhaseTwo.Rep
