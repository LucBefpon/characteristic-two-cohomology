import CharTwo.SymbolSchemeTests
import CharTwo.VertexGeometricCriterion
import CharTwo.VertexUpperRadical
import CharTwo.ManuscriptB

/-!
# Theorem B from the scheme data of the input pair

The input is a closed embedding of a split torus given by natural maps
on all test algebras and a Borel specified by a closed immersion or by
equations. Both maximality tests concern subgroup schemes. The answer
includes a unique opposite as a system of equations, and uses the
original torus embedding to evaluate every character.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {D : AffineGroup K B} {F : G.Flag} {j : D.Hom G}

namespace Flag.Data

/-- Test formulas in any presentation of the two subgroup schemes.
Weights use integral exponents on the given torus, and the character
on the opposite Borel is uniquely determined by restriction. -/
structure InputTests (d : F.Data) (red : G.Reductive) (f : G.SplitMap F.rank) : Prop where
  weight : ∀ {M : Type} [AddCommGroup M] [Module K M] (V : G.Representation M)
    (a : F.P) (x : M),
    x ∈ d.weight V a ↔ ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      V.onTest S (f.hom S t) (1 ⊗ₜ[K] x) = ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x
  upper : ∀ {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {D : AffineGroup K B} (j : D.Hom G), j.SchemeBorel → (j.point (R := K)).range = F.plus →
    ∀ (X : G.AlgebraAction C) (x : C),
    x ∈ X.upperFixed F ↔ ∀ (S : Type) [CommRing S] [Algebra K S]
      (p : C →ₐ[K] S) (b : D.Point S), (∀ χ : D.NaturalCharacter, χ.hom S b = 1) →
        X.point p (j.point b) x = p x
  radical : ∀ {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B} (j : D.Hom G),
    j.SchemeBorel → (j.point (R := K)).range = F.plus →
      ∃ w : d.upperScheme.Hom D, w.UnipotentRadical ∧ j.comp w = d.upperInclusion
  radicalIso : ∀ {B C E : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing E] [Algebra K E] {D : AffineGroup K B} {J : AffineGroup K E}
    (j : D.Hom G), j.SchemeBorel → (j.point (R := K)).range = F.plus →
    ∀ (u : J.Hom D), u.UnipotentRadical → ∀ X : G.AlgebraAction C, d.SchemeWeights red X →
      ∃ e : (j.comp u).invariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ,
        ∀ (a : F.P) (x : (j.comp u).invariants X),
          (∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
            X.rep.onTest S (f.hom S t) (1 ⊗ₜ[K] x.val) =
              ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x.val) ↔
            ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0
  characters : ∀ {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B} (j : D.Hom G),
    j.SchemeBorel → (j.point (R := K)).range = F.minus →
      ∀ a : F.P, ∃! χ : D.NaturalCharacter, j.ExtendsCharacter f a χ
  sections : ∀ {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B} (j : D.Hom G),
    j.SchemeBorel → (j.point (R := K)).range = F.minus →
    ∀ (a : F.P) (χ : D.NaturalCharacter), j.ExtendsCharacter f a χ → ∀ z : A,
    G.regular z ∈ d.nabla a ↔ ∀ (S : Type) [CommRing S] [Algebra K S]
      (g : G.Point S) (b : D.Point S),
      (g * (j.point b)⁻¹).eval z = (χ.hom S b : S) * g.eval z

theorem input_tests (d : F.Data) (red : G.Reductive) {f : G.SplitMap F.rank}
    (hf : F.T.splitMap = f) : d.InputTests red f where
  weight := d.weight_input hf
  upper _ hj hp := d.upper_input red hj hp
  radical _ hj hp := by
    let := hj.reduced
    exact d.radical_exists red hj.closed hp
  radicalIso _ hj hp _ hu X hX := by
    let := hj.reduced
    rw [←hf]
    exact d.upper_iso_any_radical red hj.closed hp hu X hX
  characters _ hj hp := d.character_input red hf hj hp
  sections _ hj hp := d.nabla_input red hf hj hp

end Flag.Data

namespace SplitMap
variable {r : ℕ} (f : G.SplitMap r) (red : G.Reductive) (hf : f.ClosedImmersion)
  (hm : f.Maximal) {U : G.SubgroupEquations} (hu : U.SchemeBorel)

/-- A direct formulation using the original weight statement. -/
theorem weights_at (hj : j.SchemeBorel)
    (hte : ∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ (j.point (R := S)).range) :
    hf.torus.WeightsAt red (hf.maximal_iff.mp hm) hj.ground :=
  hf.torus.weights_at red (hf.maximal_iff.mp hm) hj.ground (hte K)

/-- The system of equations for the opposite Borel is unique. Every
choice of root data then gives the full conclusions in the manuscript. -/
def WeightsAt : Prop :=
  ∃! V : G.SubgroupEquations, ∃ (hv : V.SchemeBorel) (e : f.Opposite U V),
    let F := flag hf hm hu hv (e K)
    U.ideal ⊔ V.ideal = RingHom.ker f.pull.toRingHom ∧ Nonempty F.Data ∧
      ∀ d : F.Data, d.IndexConventions red ∧ d.InputTests red f ∧ d.WeightsAndDegrees red

theorem scheme_weights_at (hte : f.InSubgroup U) : f.WeightsAt red hf hm hu := by
  obtain ⟨V,⟨hv,e⟩,uniq⟩ := existsUnique_opposite hf hm red hu hte
  let F := flag hf hm hu hv (e K)
  refine ⟨V,⟨hv,e,opposite_ideal hf hm red hu hv e,F.data_exists red,?_⟩,?_⟩
  · intro d
    exact ⟨d.index_conventions red,d.input_tests red hf.recover,d.weights_and_degrees red⟩
  rintro W ⟨hw,he,_⟩
  exact uniq _ ⟨hw,he⟩

theorem scheme_weights_at_hom (h : G.SchemeCriterion) (hj : j.SchemeBorel)
    (hte : ∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ (j.point (R := S)).range) :
    f.WeightsAt (G.reductive_iff_scheme.mpr h) hf hm (hj.closed.schemeBorel_equations.mpr hj) :=
  f.scheme_weights_at _ hf hm _ hte

theorem scheme_weights_at_equations (h : G.EquationCriterion)
    (hte : U.ideal ≤ RingHom.ker f.pull.toRingHom) :
    f.WeightsAt (G.reductive_iff_equations.mpr h) hf hm hu :=
  f.scheme_weights_at _ hf hm hu ((hf.le_ideal_iff U).mpr hte)

end SplitMap
end
end CharTwo.AffineGroup
