import CharTwo.SymbolAdjunctionCartan
import CharTwo.SymbolAdjunctionUniversal

/-!
# Rational induction of the opposite-Borel character

The coordinate identification compares the very space of sections in
Theorem B to the general algebraic induction functor. The adjunction
is natural in the source module and the inducing line. Evaluation at
one fixes it uniquely, and its inverse uses the matrix coefficient at
the inverse group element.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Representation
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {D : AffineGroup K B}
    {j : D.Hom G} {f : G.SplitMap F.rank}
    (d : F.Data) (red : G.Reductive) (a : F.P)

/-- A comparison with the general rational induction functor, together
with the full adjunction for all source modules and all test points. -/
def RationalInduction (j : D.Hom G) (χ : D.NaturalCharacter) : Prop :=
  (∃! q : (d.nabla a) ≃ₗ[K] (j.sections χ),
    (d.costandard red a).Intertwines (j.inductionRep χ) q.toLinearMap ∧
      ∀ x, (q x).val = d.sectionCoordinate red a x) ∧
    ∀ {M : Type} [AddCommGroup M] [Module K M] (V : G.Representation M),
      ∃! e : V.homSpace (d.costandard red a) ≃ₗ[K] (V.pullAlong j).homSpace χ.line,
        (∀ p x, (e p).val x = (p.val x).val 1) ∧
        (∀ l x, d.sectionCoordinate red a ((e.symm l).val x) = G.σ (V.coeff l.val x)) ∧
        (∀ l x (g : G.Point K), ((e.symm l).val x).val g = l.val (V.onPoints g⁻¹ x)) ∧
        ∀ l x (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
          g.eval (d.sectionCoordinate red a ((e.symm l).val x)) =
            Representation.scalar S l.val (V.onTest S g⁻¹ (1 ⊗ₜ[K] x))

theorem rational_induction_at (hf : F.T.splitMap = f) (hj : j.SchemeBorel)
    (hp : (j.point (R := K)).range = F.minus) (χ : D.NaturalCharacter)
    (hχ : j.ExtendsCharacter f a χ) : d.RationalInduction red a j χ := by
  let X := d.sectionModelAt red a hf hj hp χ hχ
  refine ⟨j.canonical_unique χ X,?_⟩
  intro M _ _ V
  refine ⟨X.reciprocity V,⟨fun p x => d.coordinate_one red a (p.val x),
    X.reciprocity_symm V,?_,fun l x _ _ _ g => X.reciprocity_symm_test V l x g⟩,?_⟩
  · intro l x g
    rw [←d.coordinate_value red a]
    exact (congrArg g.eval (X.reciprocity_symm V l x)).trans (V.inverseCoeff_ground l.val g x)
  intro e he
  exact LinearEquiv.ext fun p => Subtype.ext (LinearMap.ext fun x =>
    (he.1 p x).trans (d.coordinate_one red a (p.val x)).symm)

theorem induction_adjunction_at (hf : F.T.splitMap = f) (hj : j.SchemeBorel)
    (hp : (j.point (R := K)).range = F.minus) :
    ∃! χ : D.NaturalCharacter, j.ExtendsCharacter f a χ ∧ d.RationalInduction red a j χ := by
  obtain ⟨χ,hχ,h⟩ := d.character_input red hf hj hp a
  exact ⟨χ,⟨hχ,d.rational_induction_at red a hf hj hp χ hχ⟩,fun k hk => h k hk.1⟩

theorem lowerCharacter_extends :
    (Hull.incl F.minus).ExtendsCharacter F.T.splitMap a (d.lowerCharacter red a) := by
  intro S _ _ x t h
  have he : x = (Torus.torusInto (d.halves red).2).point ((F.T.chartEquiv S).symm t) :=
    Hull.point_inj F.minus h
  rw [he,d.lowerCharacter_torus]

theorem induction_adjunction :
    (Hull.incl F.minus).ExtendsCharacter F.T.splitMap a (d.lowerCharacter red a) ∧
    d.RationalInduction red a (Hull.incl F.minus) (d.lowerCharacter red a) :=
  ⟨d.lowerCharacter_extends red a,d.rational_induction_at red a rfl F.negative.scheme
    (Hull.rational F.minus F.negative.1.1) _ (d.lowerCharacter_extends red a)⟩

end
end CharTwo.AffineGroup.Flag.Data
