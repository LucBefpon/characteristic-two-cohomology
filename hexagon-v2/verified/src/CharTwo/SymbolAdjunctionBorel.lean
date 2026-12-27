import CharTwo.SymbolAdjunctionSections
import CharTwo.SymbolSchemeTests

/-!
# Rational induction from the opposite Borel in Theorem B

Every character of the given torus determines the character on the
opposite Borel. Its induced module is precisely the section module used
in Theorem B. The formulas apply to any presentation of that Borel.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Representation
noncomputable section
set_option autoImplicit false
variable {K A B M N S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {F : G.Flag}
    {D : AffineGroup K B} {j : D.Hom G} {f : G.SplitMap F.rank}
    (d : F.Data) (red : G.Reductive) (a : F.P)

abbrev costandard : G.Representation (d.nabla a) :=
  Induced.rep (G.separating_of_smooth red.smooth) d.weights a

abbrev lowerCharacter : (Hull.scheme F.minus).NaturalCharacter :=
  (d.borelCharacter_groupLike red a).functorial

def sectionModel :
    SectionModel (Hull.incl F.minus) (d.lowerCharacter red a) (d.costandard red a) where
  coordinate := ⟨d.sectionCoordinate red a,Induced.intertwines (G.separating_of_smooth red.smooth) d.weights a⟩
  injective := Induced.inj (G.separating_of_smooth red.smooth) d.weights a
  sections z := (d.sectionCoordinate_iff red a z).trans (d.nabla_scheme red a z)

def sectionModelAt (hf : F.T.splitMap = f) (hj : j.SchemeBorel)
    (hp : (j.point (R := K)).range = F.minus) (χ : D.NaturalCharacter)
    (hχ : j.ExtendsCharacter f a χ) : SectionModel j χ (d.costandard red a) where
  coordinate := ⟨d.sectionCoordinate red a,Induced.intertwines (G.separating_of_smooth red.smooth) d.weights a⟩
  injective := Induced.inj (G.separating_of_smooth red.smooth) d.weights a
  sections z := (d.sectionCoordinate_iff red a z).trans (d.nabla_input red hf hj hp a χ hχ z)

theorem coordinate_value (x : d.nabla a) (g : G.Point K) :
    g.eval (d.sectionCoordinate red a x) = x.val g :=
  congrFun (Induced.regular_coordinate (G.separating_of_smooth red.smooth) d.weights a x) g

theorem coordinate_one (x : d.nabla a) : G.ε (d.sectionCoordinate red a x) = x.val 1 :=
  (G.regular_one _).symm.trans (d.coordinate_value red a x 1)

theorem lowerCharacter_torus (t : Fin F.rank → Sˣ) :
    (d.lowerCharacter red a).hom S
      ((Torus.torusInto (d.halves red).2).point ((F.T.chartEquiv S).symm t)) =
        ∏ i, t i ^ a i := by
  change (d.borelCharacter_groupLike red a).character S _ = _
  rw [d.borelCharacter_laurent,Torus.schemeProjection_torus,MulEquiv.apply_symm_apply]

variable (V : G.Representation M)

/-- The actual rational Hom-space isomorphism for an arbitrary
source module and an arbitrary integral weight. -/
def adjunction : V.homSpace (d.costandard red a) ≃ₗ[K]
    (V.pullAlong (Hull.incl F.minus)).homSpace (d.lowerCharacter red a).line :=
  (d.sectionModel red a).reciprocity V

theorem adjunction_apply (p : V.homSpace (d.costandard red a)) (x : M) :
    (d.adjunction red a V p).val x = (p.val x).val 1 :=
  d.coordinate_one red a (p.val x)

theorem adjunction_inverse (l : (V.pullAlong (Hull.incl F.minus)).homSpace
    (d.lowerCharacter red a).line) (x : M) (g : G.Point K) :
    (((d.adjunction red a V).symm l).val x).val g = l.val (V.onPoints g⁻¹ x) := by
  rw [←d.coordinate_value red a]
  exact (congrArg g.eval ((d.sectionModel red a).reciprocity_symm V l x)).trans
    (V.inverseCoeff_ground l.val g x)

theorem adjunction_inverse_test (l : (V.pullAlong (Hull.incl F.minus)).homSpace
    (d.lowerCharacter red a).line) (x : M) (g : G.Point S) :
    g.eval (d.sectionCoordinate red a (((d.adjunction red a V).symm l).val x)) =
      Representation.scalar S l.val (V.onTest S g⁻¹ (1 ⊗ₜ[K] x)) :=
  (d.sectionModel red a).reciprocity_symm_test V l x g

theorem adjunction_natural {U : G.Representation N} (t : U.homSpace V)
    (p : V.homSpace (d.costandard red a)) :
    d.adjunction red a U (HomSpace.comp p t) =
      HomSpace.comp (d.adjunction red a V p) (HomSpace.restrict (Hull.incl F.minus) t) :=
  (d.sectionModel red a).natural V t p

theorem adjunction_natural_inverse {U : G.Representation N} (t : U.homSpace V)
    (l : (V.pullAlong (Hull.incl F.minus)).homSpace (d.lowerCharacter red a).line) :
    (d.adjunction red a U).symm (HomSpace.comp l (HomSpace.restrict (Hull.incl F.minus) t)) =
      HomSpace.comp ((d.adjunction red a V).symm l) t :=
  (d.sectionModel red a).natural_symm V t l

theorem adjunction_at (hf : F.T.splitMap = f) (hj : j.SchemeBorel)
    (hp : (j.point (R := K)).range = F.minus) (χ : D.NaturalCharacter)
    (hχ : j.ExtendsCharacter f a χ) :
    ∃! e : V.homSpace (d.costandard red a) ≃ₗ[K] (V.pullAlong j).homSpace χ.line,
      (∀ p x, (e p).val x = (p.val x).val 1) ∧
      ∀ l x, d.sectionCoordinate red a ((e.symm l).val x) = G.σ (V.coeff l.val x) := by
  let X := d.sectionModelAt red a hf hj hp χ hχ
  refine ⟨X.reciprocity V,⟨fun p x => d.coordinate_one red a (p.val x),
    X.reciprocity_symm V⟩,fun e he => ?_⟩
  exact LinearEquiv.ext fun p => Subtype.ext (LinearMap.ext fun x =>
    (he.1 p x).trans (d.coordinate_one red a (p.val x)).symm)

end
end CharTwo.AffineGroup.Flag.Data
