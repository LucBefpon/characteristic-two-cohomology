import PhaseTwo.CReviewAction
import PhaseTwo.CReviewStabilizer
import PhaseTwo.Multiplicity
import PhaseTwo.MultiplicityDegree
import PhaseTwo.RepMotion
import Extension.ReleaseReconciliation

/-!
# Covers and squares on the two actual orbit closures

At an open representative the quotient rings stay fixed while the marked
points move. The rank at this representative determines the defect of both
covers. The stabilizers in the square criterion are the ambient subgroup
schemes, including their infinitesimal structure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.Extension.ReleaseReconciliation
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Rep

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {z : C →ₐ[K] K} {π : B →ₐ[K] C}

section Row
variable [Algebra.FiniteType K C] {D e : ℕ}

/-- The orbit cover, field degrees and square criteria in the original
coordinate ring. The invariant ring in the row maps by its own inclusion. -/
structure Cover (red : G.Reductive) (F : G.Flag) (D e : ℕ)
    (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (z : C →ₐ[K] K) : Prop where
  row : Y.OrbitRow z (AlgHom.id K Y.firstInvariants) F D
  stabilizer : Y.schemeStabilizer z = X.schemeStabilizer y
  rank : Module.finrank K (Y.orbitDifferential z).range + e = D
  geometry : row.GeometricDegrees red e
  fields : row.FieldDegrees red e
  actual : Y.firstInvariants = Y.lieInvariants
  normalization : row.Normalization red.smooth
  squares_iff : Y.lieInvariants = squares K C ↔
    (X.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed C
  purity : StronglyFRegular C ↔ FrobeniusSplit C

omit [Algebra.FiniteType K A] in
theorem purity_of_invariants (Y : G.AlgebraAction C) [IsDomain C]
    (h : StronglyFRegular Y.firstInvariants) :
    StronglyFRegular C ↔ FrobeniusSplit C := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K C) 2 (by decide)
  let := h.char
  have hv : VeryStronglyFRegular K Y.firstInvariants :=
    veryStronglyFRegular_iff_strong.mpr h.strong
  have hf := cor_squares_fpure_iff_veryStronglyFRegular Y.firstInvariants
    (fun x => Y.squares_le (sq_mem K x)) hv
  exact ⟨fun hc => hf.mpr (veryStronglyFRegular_iff_strong.mpr hc.strong),
    fun hs => StronglyFRegular.of_affine K (veryStronglyFRegular_iff_strong.mp (hf.mp hs))⟩

theorem cover_of_model (red : G.Reductive) (m : Model X y Y z π)
    (full : Full X y) (hb : Y.BorelDetects z F)
    (hd : ringKrullDim Y.firstInvariants = ↑D)
    (h : StronglyFRegular Y.firstInvariants)
    (hr : Module.finrank K (X.orbitDifferential y).range + e = D) :
    Cover red F D e X y Y z := by
  have r := (m.bounds red.smooth full).row red hb
    (fun b => ⟨⟨b^2,Y.squares_le (sq_mem K b)⟩,rfl⟩) hd
  have hr' : Module.finrank K (Y.orbitDifferential z).range + e = D := by
    rw [Multiplicity.model_rank m,hr]
  have hs : Y.schemeStabilizer z = X.schemeStabilizer y :=
    SubgroupEquations.ext (CReview.stabilizer_model (G.separating_of_smooth red.smooth) m)
  obtain ⟨geo,fld⟩ := prop_degrees red r hr'
  obtain ⟨hn,_,_,hsq⟩ := cor_squares red r hr'
  let := r.domain
  refine ⟨r,hs,hr',geo,fld,Y.first_eq_lie,hn,?_,purity_of_invariants Y h⟩
  rw [← hs,← Y.first_eq_lie,← hsq]
  have h₁ : (OrbitRow.middle (AlgHom.id K Y.firstInvariants)).range = Y.firstInvariants := by
    ext b
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hb => ⟨⟨b,hb⟩,rfl⟩⟩
  have h₂ : (squares K C : Set C) = {b | ∃ a : C, a ^ 2 = b} :=
    Set.ext fun b => mem_squares_iff b
  rw [h₁,← h₂]
  exact ⟨congrArg SetLike.coe,fun he => SetLike.coe_injective he⟩

end Row

/-- Concrete rows with common open label and defect on the unchanged
coordinate rings of the two closures. -/
def PairedCovers (red : G.Reductive) (d : F.Data) (x : Null G) (g : G.Point K)
    (w : F.P ≃ₗ[ℤ] F.P) : Prop :=
  letI := Multiplicity.lie_finite red x
  letI := Multiplicity.group_finite red x
  ∃ J : Finset F.P, OppositionStable d J ∧
    FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
    FaceConclusion.{0} red d J (groupAction red x) (groupU red x) ∧
    antiFixed w = faceLattice d J ∧
    f_w w = r_J d J - a_w w ∧
    Nat.card (↥(antiFixed w) ⧸ imageInAntiFixed w) = 2 ^ f_w w ∧
    Cover red F (D_J d J) (f_w w)
      (G.coneAction red.smooth) (coneEval (tr x g).val (tr x g).property)
      (lieAct red x) (move (lieAct red x) (atRep x.property) g) ∧
    Cover red F (D_J d J) (f_w w)
      (G.involutionAction red.smooth) (atE red (tr x g))
      (groupAction red x) (move (groupAction red x) (groupPoint red x) g)

theorem covers_at_open (red : G.Reductive) (d : F.Data) (x : Null G) (g : G.Point K)
    {w : F.P ≃ₗ[ℤ] F.P} (ho : OpenAt F (expPoint red (tr x g)).val)
    (hw : F.Implements (expPoint red (tr x g)).val w.toLinearMap) :
    PairedCovers red d x g w := by
  let := Multiplicity.lie_finite red x
  let := Multiplicity.group_finite red x
  obtain ⟨J,⟨hj,hl,hg⟩,_⟩ := paired_face.{0} red d x
  have hc : IsConj (expPoint red x).val (expPoint red (tr x g)).val :=
    isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩
  have hweyl := (open_label red d (expPoint red (tr x g)).property hw (open_cell_self ho)).1
  obtain ⟨_,hr,hd⟩ := CReview.counts hj hl hc ho hw
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have rg : Module.finrank K ((G.involutionAction red.smooth).orbitDifferential
      (atE red (tr x g))).range + f_w w = D_J d J := by
    rw [atE,involution_orbitDifferential_rank red.smooth rank hweyl.involutive
      hweyl.signed_mem hw (expPoint red (tr x g)).property,
      Nat.add_assoc,f_w_add_a_w w hweyl.involutive,hd]
  have rl : Module.finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval (tr x g).val (tr x g).property)).range + f_w w = D_J d J := by
    rw [← orbit_differential_rank red (tr x g)]
    exact rg
  obtain ⟨bl,bg⟩ := paired_detects red x g ho
  have fl := cone_full red (tr x g)
  exact ⟨J,hj,hl,hg,CReview.anti_eq_faceLattice hj hl hc ho hw,
    by rw [f_w,hr],defect_card_eq w hweyl.involutive,
    cover_of_model red (moved_cone_model red x g) fl bl hl.ring.dimension hl.ring.strong rl,
    cover_of_model red (moved_group_model red x g) (group_full red (tr x g) fl) bg
      hg.ring.dimension hg.ring.strong rg⟩

/-- Every pair admits such representatives, without a supplied orbit row,
dimension, rank, normality assumption or smoothness assumption. -/
theorem covers (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      OpenAt F (expPoint red (tr x g)).val ∧
      F.Implements (expPoint red (tr x g)).val w.toLinearMap ∧ PairedCovers red d x g w := by
  obtain ⟨g,ho,w,hw,_⟩ := exists_open_pair red d x
  exact ⟨g,w,ho,hw,covers_at_open red d x g ho hw⟩

end PhaseTwo.ManuscriptOrbit
end
