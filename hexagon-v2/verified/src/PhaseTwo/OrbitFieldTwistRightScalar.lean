import PhaseTwo.OrbitFieldTwistRightAction

/-! # Base change on the embedded translation algebra of the Frobenius image subgroup -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open OrbitFieldChain Scalar FrobeniusAction
variable {L : Type} [Field L] [Algebra K L] [Algebra.FiniteType K A]
    [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
    (s : G.Smooth)


include hw hp in
theorem orbit_scalar_ideal : (twistSubgroup X p).ideal.map
    (rightScalar (baseIso (G := G) L s)) = (twistSubgroup Y q).ideal := by
  let e := baseIso (G := G) L s
  rw [rightScalar,← Ideal.map_map,twist_scalar_ideal w hw hp s]
  have he : imageIdeal (e.hom.comp (twistSubgroup Y q).incl) =
      (twistSubgroup Y q).ideal.comap e.hom.pull.toRingHom := by
    exact congrArg (Ideal.comap e.hom.pull.toRingHom) (twistSubgroup Y q).kernel
  rw [he]
  exact Ideal.map_comap_of_surjective _ (iso_pull e).2 _

def orbitBase : twistRight X p →+* twistRight Y q :=
  rightBase (baseIso (G := G) L s) (orbit_scalar_ideal w hw hp s)

theorem orbitBase_extends : Extends K L (orbitBase w hw hp s) :=
  rightBase_extends _ (orbit_scalar_ideal w hw hp s)

theorem orbitBase_pull (a : twistRight X p) :
    (G.extendField L).relativeFrobenius.pull (orbitBase w hw hp s a).val =
      (1:L) ⊗ₜ[K] G.relativeFrobenius.pull a.val := by
  change (G.extendField L).relativeFrobenius.pull
    ((baseIso (G := G) L s).hom.pull ((1:L) ⊗ₜ[K] a.val)) = _
  rw [baseIso_pull,Hom.scalarExtension_pull]

theorem orbitTranslation_change (a : twistRight X p) :
    (orbitTranslation Y q).ρ (orbitBase w hw hp s a) =
      FrobeniusAction.change (G := G) s (orbitBase_extends w hw hp s)
        ((orbitTranslation X p).ρ a) :=
  translation_change _ (orbit_scalar_ideal w hw hp s) a

theorem orbitTranslation_point {R : Type} [CommRing R] [Algebra L R]
    [Algebra K R] [IsScalarTower K L R] (b : twistRight Y q →ₐ[L] R)
    (z : (G.extendField L).frobeniusTwist.Point R) :
    (orbitBase_extends w hw hp s).point ((orbitTranslation Y q).point b z) =
      (orbitTranslation X p).point ((orbitBase_extends w hw hp s).point b)
        (G.frobeniusTwist.restrictPoint L R ((baseIso (G := G) L s).hom.point z)) :=
  change_point s (orbitBase_extends w hw hp s) (orbitTranslation_change w hw hp s) b z

end
end PhaseTwo.OrbitField
