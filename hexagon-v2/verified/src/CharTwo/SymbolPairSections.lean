import CharTwo.SymbolPairRepresentations
import CharTwo.SymbolAdjunctionCartan

/-!
# Transport of the costandard sections

Pullback on regular functions respects the opposite-Borel law with
the given sign. It transports the rational translation action and the
section product in every weight.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

def pullFunction : (H.Point K → K) ≃ₐ[K] (G.Point K → K) where
  toFun f g := f (i.hom.point g)
  invFun f g := f (i.inv.point g)
  left_inv f := funext fun x => congrArg f (i.hom_point x)
  right_inv f := funext fun x => congrArg f (i.inv_point x)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pullFunction_apply (f : H.Point K → K) (g : G.Point K) :
    i.pullFunction f g = f (i.hom.point g) := rfl

theorem regular_pull (f : H.Point K → K) : G.Regular (i.pullFunction f) ↔ H.Regular f := by
  rw [← regular_range_iff,← regular_range_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨i.inv.pull a,funext fun y => ?_⟩
    change G.regular a (i.inv.point y) = f y
    change G.regular a = i.pullFunction f at ha
    rw [ha,i.pullFunction_apply,i.hom_point]
  rintro ⟨a,rfl⟩
  exact ⟨i.hom.pull a,rfl⟩

namespace Alignment
variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)

def oppositePoints : F.minus ≃* J.minus where
  toFun x := ⟨i.hom.point x.val,(c.negative x.val).mpr x.property⟩
  invFun y := ⟨i.inv.point y.val,(c.negative _).mp (by rw [i.hom_point];exact y.property)⟩
  left_inv x := Subtype.ext (i.inv_point x.val)
  right_inv y := Subtype.ext (i.hom_point y.val)
  map_mul' x y := Subtype.ext (map_mul i.hom.point x.val y.val)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)

theorem opposite_character (a : J.P) (y : F.minus) :
    d.oppositeCharacter t a (c.oppositePoints y) = b.oppositeCharacter s (c.e a) y := by
  let χ := (d.oppositeCharacter t a).comp c.oppositePoints.toMonoidHom
  have he : χ = b.oppositeCharacter s (c.e a) := by
    apply b.oppositeCharacter_unique
    intro v
    have h : c.oppositePoints (F.negativeTorus v) =
        J.negativeTorus (pullPoints K c.e.toLinearMap v) := Subtype.ext (c.pull v)
    change d.oppositeCharacter t a (c.oppositePoints (F.negativeTorus v)) = _
    rw [h,d.oppositeCharacter_torus,c.character_eq]
  exact DFunLike.congr_fun he y

include s t in
theorem section_iff (a : J.P) (f : H.Point K → K) :
    i.pullFunction f ∈ b.nabla (c.e a) ↔ f ∈ d.nabla a := by
  rw [b.nabla_iff_borel s,d.nabla_iff_borel t,i.regular_pull]
  apply and_congr_right
  intro _
  constructor
  · intro h g y
    obtain ⟨x,hx⟩ := (i.points K).surjective g
    obtain ⟨z,rfl⟩ := c.oppositePoints.surjective y
    change i.hom.point x = g at hx
    have he := h x z
    rw [pullFunction_apply,pullFunction_apply,map_mul,map_inv,hx,← c.opposite_character b d s t]
      at he
    exact he
  intro h g y
  rw [pullFunction_apply,pullFunction_apply,map_mul,map_inv,← c.opposite_character b d s t]
  exact h _ (c.oppositePoints y)

def sections (a : J.P) : d.nabla a ≃ₗ[K] b.nabla (c.e a) :=
  i.pullFunction.toLinearEquiv.ofSubmodules _ _
    (submodule_map _ (c.section_iff b d s t a))

theorem sections_apply (a : J.P) (x : d.nabla a) (g : G.Point K) :
    (c.sections b d s t a x).val g = x.val (i.hom.point g) := rfl

theorem coordinate (a : J.P) (x : d.nabla a) :
    b.sectionCoordinate s (c.e a) (c.sections b d s t a x) =
      i.hom.pull (d.sectionCoordinate t a x) := by
  apply G.separating_of_smooth s.smooth
  intro g
  rw [← Hom.point_eval,b.coordinate_value,d.coordinate_value,c.sections_apply]

theorem translates (a : J.P) : i.Intertwines (b.costandard s (c.e a))
    (d.costandard t a) (c.sections b d s t a) := by
  intro g x
  simp only [Flag.Data.costandard,Induced.onPoints]
  apply Subtype.ext
  funext y
  rw [inducedAct_apply,c.sections_apply,c.sections_apply,inducedAct_apply,map_mul,map_inv]

theorem section_product (a l : J.P) (x : d.nabla a) (y : d.nabla l) :
    (c.sections b d s t (a+l) (d.multiplySections a l x y)).val =
      (b.multiplySections (c.e a) (c.e l) (c.sections b d s t a x) (c.sections b d s t l y)).val :=
  rfl

def costandardWeight (a μ : J.P) :
    d.schemeWeight (d.costandard t a) μ ≃ₗ[K]
      b.schemeWeight (b.costandard s (c.e a)) (c.e μ) :=
  c.weightEquiv b d μ (c.translates b d s t a)

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
