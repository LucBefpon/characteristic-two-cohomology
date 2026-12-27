import PhaseTwo.RepCFaceOrder

/-!
# Open orbit labels recover the face of surviving weights
-/

noncomputable section
namespace PhaseTwo.CReview

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
open _root_.PhaseTwo.Chart
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {I J : Finset F.P} {w v : F.P ≃ₗ[ℤ] F.P} {n y : G.Point K} {x x₀ : Null G}
    {red : G.Reductive}


open CharTwo.AffineGroup.AlgebraAction CharTwo.Highest

omit [Algebra.FiniteType K A] [CharP K 2] in
/-- A character trivial on the fixed torus is reversed by the involution.
This uses the norms of points, without dividing characters by two. -/
theorem reverse_of_norm (hw : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    {a : F.P} (ha : ∀ t, F.T.τ t * n = n * F.T.τ t → character a t = 1) :
    w a = -a := by
  have hiw := action_involutive hw hi
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
  obtain ⟨s,_,hs⟩ := hw t
  change ∀ i, character (w i) t = character i s at hs
  have he : F.T.τ (t*s) * n = n * F.T.τ (t*s) := by
    obtain ⟨r,hr,hr'⟩ := hw (t*s)
    have hrts : r = t*s := by
      apply character_separates_points
      intro i
      have hi' := w.symm_apply_apply i
      rw [hiw] at hi'
      rw [← hr',LinearEquiv.coe_coe,character_mul,character_mul,← hs (w i),hi',hs,mul_comm]
    rw [hrts] at hr
    exact (mul_inv_cancel_left n (F.T.τ (t*s) * n)).symm.trans
      (congrArg (n * ·) ((mul_assoc _ _ _).symm.trans hr))
  apply ht
  have hm := ha _ he
  rw [character_mul,← hs,mul_comm] at hm
  rw [character_neg]
  exact eq_inv_of_mul_eq_one_left hm

/-- The entire dominant anti-invariant monoid, without a saturation or finite
index qualification, equals the face in Theorem C. -/
theorem face_iff (hx : FaceConclusion.{u} red d J (lieAct red x) (lieU red x))
    (hn : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hw : F.Implements n w.toLinearMap) (a : F.P) :
    a ∈ FaceData.face d J ↔ d.Dominant a ∧ w a = -a := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hn
  have he : (expPoint red (tr x g)).val = n := (expPoint_equivariant red g x).trans hg
  rw [← he] at ho hw
  have hi := (invol_iff _).mp (expPoint red (tr x g)).property
  have hb := borel_dense red d _ ho
  obtain ⟨U⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  have hsv (i : d.Λ) : i ∈ survivingWeights U (lieU red (tr x g)) ↔
      i.val ∈ FaceData.face d J := by
    rw [← survive_quotients U (untwist_tr red x g)]
    exact hx.survives U i
  constructor
  · intro ha
    let i : d.Λ := ⟨a,ha.1⟩
    refine ⟨ha.1.2,reverse_of_norm hw hi ?_⟩
    intro t ht
    have hc : F.T.τ t * (expPoint red (tr x g)).val * (F.T.τ t)⁻¹ =
        (1 : G.Point K) * (expPoint red (tr x g)).val * 1⁻¹ := by
      rw [ht,mul_inv_cancel_right,one_mul,inv_one,mul_one]
    exact highest_character (red := red) hb (highestVec U i) (highestVec_weight U i)
      ((hsv i).mpr ha) t ((congrArg Subtype.val (tr_pair red (tr x g) hc)).trans (localAd_one _))
  rintro ⟨hd,ha⟩
  obtain ⟨b,hb',hb''⟩ := detected_line red (tr x g) hd hw hi ha
  have hm := (highest_evaluation (red := red) hb b hb').mpr hb''
  let i : d.Λ := ⟨a,upperFixed_weight_mem_Λ U hb' (fun hh => hm (by rw [hh,map_zero]))⟩
  apply (hsv i).mp
  change lieU red (tr x g) (highestVec U i).val ≠ 0
  intro hz
  exact hm (by
    rw [upperFixed_eq_smul_highestVec U (lam := i) (x := b) hb',Subalgebra.coe_smul,
      map_smul,hz,smul_zero])

end PhaseTwo.CReview
end
