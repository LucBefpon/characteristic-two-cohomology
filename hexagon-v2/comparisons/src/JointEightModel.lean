import TargetBridgeChart
import FrobBridgeAtlas
import QuotAtlasStalkMap

/-! Restore K-algebras on the supplied space.  This is used for the
projective model, whose underlying sections and germs are kept verbatim. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas TargetBridge FrobBridge
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [TopologicalSpace Y] {S : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : S.Cover T)

def model : LRS K Y where
  obj := S.obj
  res := S.res
  id := S.id
  comp := S.comp
  glue := S.glue
  stalk y := S.stalks y
  sloc := local_of_cover a.charts a.cover
  germ {U} {x} m := (germ S.stalks (⟨x,m⟩ : U)).comp (a.equiv U).toAlgHom
  germ_res i h s := (supplied a).germ_res i h s
  rep := (supplied a).rep
  eq := (supplied a).eq_germ

theorem model_germ {U : Opens Y} {y : Y} (m : y ∈ U) (s : S.obj U) :
    ((model a).germ m s : S.stalks y).val = S.gen ⟨y,m⟩ s := rfl

/-- A full affine patch gives the prime-localization chart required
by the geometric target interface, with the prescribed coordinate map. -/
def modelChart (i : ι) : TargetBridge.Chart (model a) (T i) (a.dom i) where
  spec := (a.patch i).homeo (a.onto i)
  coord := (a.patch i).coord
  loc x := by
    let q := (a.patch i).pt x
    let u := ((model a).germ x.property).comp (a.patch i).coord
    let := u.toRingHom.toAlgebra
    let := (QuotAtlas.Sections.coord K E q).toRingHom.toAlgebra
    let : IsLocalization.AtPrime (Base.rings K (T i) E q) q.asIdeal :=
      QuotAtlas.coord_atPrime q
    let e := Subalgebra.equivOfEq _ _ ((a.patch i).stalk_eq x)
    let v : (model a).stalk x.val ≃ₐ[T i] Base.rings K (T i) E q :=
      AlgEquiv.ofRingEquiv (f := e.toRingEquiv)
        (fun r => Subtype.ext ((a.patch i).value ⟨x.val,x.property⟩ r))
    exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl v.symm

#print axioms model
#print axioms modelChart
end JointEight
end
