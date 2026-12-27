import CharTwo.VertexSchemeCharacter
import CharTwo.VertexSchemeAlgebra
import CharTwo.SymbolIndexInduced

/-!
# Regular induction from the full opposite Borel scheme

For every weight, the space used in Theorem B is the space of regular
functions with the right Borel transformation law, tested on arbitrary
algebras. This identification commutes with every extension of scalars.
The sign convention is f(gb⁻¹) = λ(b) f(g).
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A S : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing S] [Algebra K S] {G : AffineGroup K A}
    {F : G.Flag} (d : F.Data) (red : G.Reductive) (a : F.P)

def borelCharacter : Hull.Coord F.minus :=
  Hull.π F.minus (d.oppositeCharacter_regular red a).choose

theorem borelCharacter_eval (b : F.minus) :
    (Hull.member F.minus b.property).eval (d.borelCharacter red a) =
      (d.oppositeCharacter red a b : K) :=
  (d.oppositeCharacter_regular red a).choose_spec b

theorem borelCharacter_groupLike : (Hull.scheme F.minus).GroupLike (d.borelCharacter red a) := by
  apply Hull.groupLike F.minus F.negative.1.1
  · exact (d.borelCharacter_eval red a 1).trans (by rw [map_one,Units.val_one])
  intro x y hx hy
  let m : F.minus := ⟨x,hx⟩
  let n : F.minus := ⟨y,hy⟩
  exact (d.borelCharacter_eval red a (m*n)).trans (by
    rw [map_mul,Units.val_mul,←d.borelCharacter_eval red a m,←d.borelCharacter_eval red a n])

theorem borelCharacter_inv {b : G.Point K} (hb : b ∈ F.minus) :
    (Hull.member F.minus hb).eval ((Hull.scheme F.minus).σ (d.borelCharacter red a)) =
      (d.oppositeCharacter red a (⟨b,hb⟩ : F.minus)⁻¹ : K) := by
  have e : (Hull.member F.minus hb)⁻¹ = Hull.member F.minus (F.minus.inv_mem hb) :=
    Hull.point_inj F.minus (by rw [map_inv,Hull.incl_member,Hull.incl_member])
  rw [←Point.inv_eval,e]
  exact d.borelCharacter_eval red a (⟨b,hb⟩ : F.minus)⁻¹

abbrev sectionCoordinate : d.nabla a →ₗ[K] A :=
  Induced.coordinate (G.separating_of_smooth red.smooth) d.weights a

theorem sectionCoordinate_iff (z : A) :
    z ∈ (d.sectionCoordinate red a).range ↔ G.regular z ∈ d.nabla a := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [sectionCoordinate,Induced.regular_coordinate]
    exact x.property
  intro hz
  refine ⟨⟨_,hz⟩,Induced.regular_inj (G.separating_of_smooth red.smooth) ?_⟩
  exact Induced.regular_coordinate _ d.weights a _

theorem sections_character (z : A) :
    z ∈ (d.sectionCoordinate red a).range ↔
      ∀ (b : G.Point K) (hb : b ∈ F.minus), G.rightRegular.rep.onPoints b z =
        (Hull.member F.minus hb).eval ((Hull.scheme F.minus).σ (d.borelCharacter red a)) • z := by
  rw [d.sectionCoordinate_iff,d.nabla_iff_borel red a,G.rightRegular_points]
  constructor
  · rintro ⟨_,h⟩ b hb
    apply G.separating_of_smooth red.smooth
    intro g
    rw [←G.regular_apply,G.regular_right,map_smul,smul_eq_mul,d.borelCharacter_inv red a hb]
    have he := h g (⟨b,hb⟩ : F.minus)⁻¹
    change G.regular z (g*(b⁻¹)⁻¹) = _ at he
    rw [inv_inv] at he
    exact he
  intro h
  refine ⟨regular_range_iff.mp ⟨z,rfl⟩,fun g b => ?_⟩
  rw [←G.regular_right,h _ (F.minus.inv_mem b.property),G.regular_apply,map_smul,
    smul_eq_mul,d.borelCharacter_inv red a (F.minus.inv_mem b.property)]
  change (d.oppositeCharacter red a (b⁻¹)⁻¹ : K) * g.eval z = _
  rw [inv_inv]
  rfl

theorem nabla_scheme (z : A) :
    G.regular z ∈ d.nabla a ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (b : (Hull.scheme F.minus).Point S),
        (g*((Hull.incl F.minus).point b)⁻¹).eval z =
          ((d.borelCharacter_groupLike red a).character S b : S) * g.eval z := by
  rw [←d.sectionCoordinate_iff red a z,d.sections_character red a z,
    ←Representation.eigen_iff_ground F.minus G.rightRegular.rep F.negative.1.1,
    AlgebraAction.eigen_iff_test]
  constructor
  · intro h S _ _ g b
    have he := h S g.eval b⁻¹
    rw [map_inv,←Point.inv_eval,inv_inv] at he
    exact he
  intro h S _ _ p b
  have he := h S ⟨p⟩ b⁻¹
  rw [map_inv,inv_inv,GroupLike.value,Point.inv_eval] at he
  exact he

theorem nabla_base (x : S ⊗[K] A) :
    x ∈ ((d.sectionCoordinate red a).baseChange S).range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (e : S →ₐ[K] R) (g : G.Point R)
          (b : (Hull.scheme F.minus).Point R),
        productMap e (g*((Hull.incl F.minus).point b)⁻¹).eval x =
          ((d.borelCharacter_groupLike red a).character R b : R) * productMap e g.eval x := by
  rw [Representation.eigenOver_iff G.rightRegular.rep F.minus _ F.negative.1.1
    (Induced.inj (G.separating_of_smooth red.smooth) d.weights a) (d.sections_character red a),
    G.rightRegular.eigenOver_test]
  constructor
  · intro h R _ _ e g b
    have he := h R e g.eval b⁻¹
    rw [map_inv,←Point.inv_eval,inv_inv] at he
    exact he
  intro h R _ _ e p b
  have he := h R e ⟨p⟩ b⁻¹
  rw [map_inv,inv_inv,GroupLike.value,Point.inv_eval] at he
  exact he

/-- The induced action is left translation over these same test rings. -/
theorem nabla_translation (g y : G.Point S) (x : S ⊗[K] ↥(d.nabla a)) :
    let hd := G.separating_of_smooth red.smooth
    Induced.value hd d.weights a y ((Induced.rep hd d.weights a).onTest S g x) =
      Induced.value hd d.weights a (g⁻¹*y) x :=
  Induced.onTest _ d.weights a g y x

end
end CharTwo.AffineGroup.Flag.Data
