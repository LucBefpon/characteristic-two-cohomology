import PhaseTwo.ManuscriptOrbitFaces
import PhaseTwo.RepCFaceOrder

/-!
# Surviving weights detect arbitrary invariant closed subsets

For an orbit with face J, the weight δ_J pairs strictly positively
outside J. Any other orbit on which this weight survives therefore
contains the first orbit in its closure. Testing this one weight for
each orbit suffices, including for reducible unions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Rep

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

theorem test_order {B P T : Type} [CommRing B] (L : T → Ideal B) (f : P → B)
    (sep : ∀ x, ∃ i, f i ∉ L x ∧ ∀ y, f i ∉ L y → L y ≤ L x)
    {I J : Ideal B} (hI : I = ⨅ x, ⨅ (_ : I ≤ L x), L x)
    (hJ : J = ⨅ x, ⨅ (_ : J ≤ L x), L x) :
    I ≤ J ↔ {i | f i ∉ J} ⊆ {i | f i ∉ I} := by
  refine ⟨fun ht _ hj hi => hj (ht hi),?_⟩
  intro hs b hb
  rw [hJ]
  simp only [Submodule.mem_iInf]
  intro x hx
  obtain ⟨i,hi,hu⟩ := sep x
  have hn : f i ∉ I := hs (show f i ∉ J from fun he => hi (hx he))
  by_contra h
  apply hn
  rw [hI]
  simp only [Submodule.mem_iInf]
  intro y hy
  by_contra he
  exact h (hu y he (hy hb))

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (red : G.Reductive)
    (u : d.UpperIso (G.cupUntwist red.smooth))

/-- Restrict the ambient highest lines as functions on the closed set. -/
def lieWeights (I : Ideal G.Cone) : Set d.Λ :=
  {i | G.evalH (highestVec u i).val.val ∉ I}

/-- On the group side we use the isomorphism given by the splitting. -/
def groupWeights (I : Ideal G.Involutions) : Set d.Λ :=
  {i | G.evalT (splitting red (G.barExt (highestVec u i).val.val)) ∉ I}

theorem lie_weights_orbit (x : Null G) :
    lieWeights red u (coneIdeal x) = survivingWeights u (lieU red x) := by
  ext i
  change G.evalH (highestVec u i).val.val ∉ coneIdeal x ↔
    cupL red x (highestVec u i).val.val ≠ 0
  exact not_congr ((coneIdeal_mem red x _).trans (cupL_zero red x _).symm)

theorem group_weights_orbit (x : Null G) :
    groupWeights red u (groupIdeal red x) = survivingWeights u (groupU red x) := by
  ext i
  let b := (highestVec u i).val.val
  change G.evalT (splitting red (G.barExt b)) ∉ groupIdeal red x ↔ cupG red x b ≠ 0
  rw [← Subtype.val_inj.ne,cupG_apply,Subalgebra.coe_zero]
  exact not_congr Ideal.Quotient.eq_zero_iff_mem.symm

/-- The transported closed set has exactly the same surviving weights.
This equality uses the full ambient highest lines and applies to unions. -/
theorem psi_weights {I : Ideal G.Involutions} (hr : I.IsRadical) :
    lieWeights red u (psiIdeal red (splitting red) I) = groupWeights red u I := by
  ext i
  let b := (highestVec u i).val.val
  have he : evalExt red (G.barExt b) = G.evalH b := by
    rw [evalExt_apply,red.extEvaluation_bar]
    rfl
  change G.evalH b ∉ psiIdeal red (splitting red) I ↔
    G.evalT (splitting red (G.barExt b)) ∉ I
  rw [← he]
  change G.barExt b ∉ (psiIdeal red (splitting red) I).comap (evalExt red).toRingHom ↔ _
  rw [psiIdeal_comap_evalExt red (splitting red) hr]
  rfl

theorem weight_witness (x : Null G) :
    ∃ i, i ∈ lieWeights red u (coneIdeal x) ∧
      ∀ y : Null G, i ∈ lieWeights red u (coneIdeal y) → coneIdeal y ≤ coneIdeal x := by
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  obtain ⟨J,⟨hj,hx,_⟩,_⟩ := paired_face.{0} red d x
  have hδ := deltaFace_mem_face h hd (h.opposes e) hj
  let i : d.Λ := ⟨deltaFace d J,face_le_Λ d J hδ.1⟩
  refine ⟨i,?_,?_⟩
  · rw [lie_weights_orbit,hx.survives u]
    exact hδ.1
  intro y hy
  obtain ⟨L,⟨hl,hs,_⟩,_⟩ := paired_face.{0} red d y
  rw [lie_weights_orbit,hs.survives u] at hy
  have hsub : L ⊆ J := by
    intro a ha
    by_contra hn
    have hz : Lattice.pair (deltaFace d J) (d.coroot a) = 0 := (mem_face.mp hy).2 a ha
    have hp := hδ.2 a (Finset.mem_sdiff.mpr ⟨hl.1 ha,hn⟩)
    omega
  exact (face_order red hs hx).mpr (fun _ hb => ⟨hb.1,fun a ha => hb.2 a (hsub ha)⟩)

theorem lie_order {I J : Ideal G.Cone} (hr : I.IsRadical) (hs : J.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.coneAction red.smooth).act g a ∈ I)
    (hj : ∀ g : G.Point K, ∀ a ∈ J, (G.coneAction red.smooth).act g a ∈ J) :
    I ≤ J ↔ lieWeights red u J ⊆ lieWeights red u I :=
  test_order coneIdeal (fun i => G.evalH (highestVec u i).val.val)
    (weight_witness red u) (cone_inter red hr hi) (cone_inter red hs hj)

theorem group_order {I J : Ideal G.Involutions} (hr : I.IsRadical) (hs : J.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.involutionAction red.smooth).act g a ∈ I)
    (hj : ∀ g : G.Point K, ∀ a ∈ J, (G.involutionAction red.smooth).act g a ∈ J) :
    I ≤ J ↔ groupWeights red u J ⊆ groupWeights red u I := by
  refine test_order (groupIdeal red)
    (fun i => G.evalT (splitting red (G.barExt (highestVec u i).val.val)))
    ?_ (group_inter red hr hi) (group_inter red hs hj)
  have he (x : Null G) : groupWeights red u (groupIdeal red x) = lieWeights red u (coneIdeal x) := by
    rw [← psi_weights red u (groupIdeal_prime red x).isRadical,psiIdeal_eq]
  intro x
  obtain ⟨i,hi,ht⟩ := weight_witness red u x
  refine ⟨i,show i ∈ groupWeights red u (groupIdeal red x) from (he x).symm ▸ hi,?_⟩
  intro y hy
  apply (inclusion_iff red y x).mp
  apply ht
  rw [← he]
  exact hy

/-- A proper orbit closure inside another has a drop of at least two
in actual Krull dimension on each side of the correspondence. -/
theorem boundary (x y : Null G) (h : coneIdeal x < coneIdeal y) :
    ringKrullDim (Coord y.property) + 2 ≤ ringKrullDim (Coord x.property) ∧
    ringKrullDim (GroupCoord red y) + 2 ≤ ringKrullDim (GroupCoord red x) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨J,⟨hj,hx,gx⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨L,⟨hl,hy,gy⟩,_⟩ := paired_face.{0} red d y
  have ht : FaceData.face d L < FaceData.face d J :=
    ⟨(face_order red hx hy).mp h.le,fun he => h.not_ge ((face_order red hy hx).mpr he)⟩
  have hd := boundary_codim_ge_two red hj hl ht
  rw [hy.dimension,hx.dimension,gy.dimension,gx.dimension]
  constructor <;> exact_mod_cast hd

end PhaseTwo.ManuscriptOrbit
end
