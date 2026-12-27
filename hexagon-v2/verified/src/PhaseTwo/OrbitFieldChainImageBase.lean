import PhaseTwo.OrbitFieldChainImageScalar

/-! # The Frobenius image subgroup commutes with field extension -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp


open FrobeniusAction

theorem twist_scalar_ideal (s : G.Smooth) :
    ((twistSubgroup X p).ideal.map (incl K L (Relative.Twist K A))) =
      imageIdeal ((baseIso (G := G) L s).hom.comp (twistSubgroup Y q).incl) := by
  obtain ⟨e,he⟩ := KernelField.stabilizer_iso w hw hp
  rw [twistSubgroup,schemeImage_ideal,imageIdeal_scalar_comp,← baseIso_comp L s,
    ← imageIdeal_iso _ e]
  let i := (baseIso (G := G) L s).hom
  let f := (G.extendField L).relativeFrobenius
  change imageIdeal ((i.comp f).comp (((X.schemeStabilizer p).incl.scalarExtension L).comp e.hom)) = _
  rw [he]
  apply Ideal.ext
  intro a
  change i.pull a ∈ imageIdeal (f.comp (Y.schemeStabilizer q).incl) ↔
    i.pull a ∈ imageIdeal (twistSubgroup Y q).incl
  rw [show imageIdeal (twistSubgroup Y q).incl = (twistSubgroup Y q).ideal from
    (twistSubgroup Y q).kernel,twistSubgroup,schemeImage_ideal]

theorem twist_scalar (s : G.Smooth) :
    ∃ e : (twistSubgroup Y q).scheme.Isomorphism ((twistSubgroup X p).scheme.extendField L),
      ((twistSubgroup X p).incl.scalarExtension L).comp e.hom =
        (baseIso (G := G) L s).hom.comp (twistSubgroup Y q).incl := by
  apply closed_iso _ (ABReview.closed_scalar L (twistSubgroup X p).immersion)
  · rw [← imageIdeal_scalar,show imageIdeal (twistSubgroup X p).incl = (twistSubgroup X p).ideal from
      (twistSubgroup X p).kernel,twist_scalar_ideal w hw hp s]
  intro a
  obtain ⟨b,rfl⟩ := (twistSubgroup Y q).immersion a
  obtain ⟨c,rfl⟩ := (iso_pull (baseIso (G := G) L s)).2 b
  exact ⟨c,rfl⟩

end
end PhaseTwo.OrbitFieldChain
