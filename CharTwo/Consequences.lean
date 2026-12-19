import CharTwo.DirectStatements
import CharTwo.FamilyTheorem
import CharTwo.StrongTheorem
import CharTwo.SymbolBiOrderLevel
import CharTwo.SymbolBiOrderGood
import CharTwo.VertexOrbit
import CharTwo.VertexOrbitOpen
import CharTwo.SymbolParityCorollary
import CharTwo.CentralDescent
import CharTwo.Examples
import CharTwo.Highest
import CharTwo.FamilyFields

/-!
# Statements, geometric consequences, central descent, highest cocycles, Section 11, and examples

This top-level umbrella theorem `CharTwo.consequences` covers the complete
48-page manuscript: Theorems A and B (`DirectStatements`, including the arbitrary-field
corollary), the relative extended Rees family (`thm:relative`), strong
`F`-regularity and the bifiltration (`cor:strong`, `eq:bifiltration`), strengthened
arbitrary-field Section 11 (`FamilyFields`, splitting condition without `F`-finiteness,
`eq:row`, and displayed height-graded Rees algebra `gr_W R^{(-1)}`), Lemma 2.2
(`lem:borel`, `eq:transverse`), Proposition 10.7 (`prop:highest`, `eq:highest`),
the Section 9 reduced tangent cone of `I` at `1`, the orbit theorem (`thm:orbit`),
orbit ranks, cover degrees, fibers and the square criterion (`lem:ranks`, `prop:degrees`,
`cor:squares`), the parity corollary (`cor:parity`), general central descent
(`prop:centralimages`, order strictness, and torus/product reductions), and all
explicit examples, remarks, and classical and exceptional degree tables (`ex:sl2`
including Lie derivations and Tate pullbacks, Cotner's `PGL₂`, coupled quotient,
`rem:slthree`, `ex:sl3`, `A–D`, `G₂–E₈`, `B_{4j+1}`, `SL₄`, Type `E₇` with
unconditional `dim ∇(ω₇) = dim Ext³ = dim H³ = 56`, `ex:change-type` for `G₂` vs
`SL₄`, `ex:spin` determinants/Pfaffians/45-term `E₇` cubic/`E₈` matching, and
`prop:spfour` for `Sp₄` with bigrading).
The parameter algebra of the relative comparison can have any universe.
-/
namespace CharTwo
open AffineGroup
set_option autoImplicit false
universe v

structure Consequences : Prop where
  statements : DirectStatements
  relative : ∀ (K : Type) [Field K] [CharP K 2]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive), h.RelativeAt.{v}
  rings : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (_ : G.Reductive),
    Singularities G.FirstExt ∧ Singularities G.T ∧ Singularities G.tateRees ∧
      ∀ P : PrimeSpectrum (Polynomial K), Singularities (Family.fiberAt G.tateRees P)
  at_flag : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) (F : G.Flag) (d : F.Data), d.StrongAt h
  bifiltration : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) (F : G.Flag) (d : F.Data),
    (∀ (m : ℤ) (q : ℕ), ∃ (U : G.Representation ((d.tateChain h).meetAt (G.uOrder q) m))
      (V : G.Representation (d.levelOrderGrade h m q))
      (W : G.Representation ↥((d.extChain h).meetAt (G.uDegree q) m)),
      Representation.TestMap U (G.tateUntwist h.smooth).rep
        ((d.tateChain h).meetAt (G.uOrder q) m).subtype ∧
      Representation.TestMap U V (BiOrder.Compatible.levelClass G.uOrder (d.tateChain h) m q) ∧
      Representation.TestMap W (G.extUntwist h.smooth).rep
        ((d.extChain h).meetAt (G.uDegree q) m).subtype ∧
      Representation.TestMap V W (d.levelOrderEquiv h m q).toLinearMap ∧
      Representation.TestMap W V (d.levelOrderEquiv h m q).symm.toLinearMap) ∧
    (∀ j : ℤ, ∃ J : d.SectionSeries (h.orderRep j.toNat) (fun i => j ≤ d.degree i.val),
      J.Rational (G.separating_of_smooth h.smooth) ∧
      ∀ m : ℤ, ∃ k, J.stage k = d.W (h.orderRep j.toNat) m)
  orbit : TheoremOrbit
  degrees : PropositionDegrees
  parity : CorollaryParity
  central : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], CentralDescentStatement K
  examples : ExamplesStatement
  highest : HighestTheorem
  family_fields : FamilyFieldsStatement.{v}

theorem consequences : Consequences.{v} where
  statements := directStatements
  relative := relativeTheorem
  rings := strongRings
  at_flag := strongCorollary
  bifiltration _ _ _ _ _ _ _ _ _ h _ d := ⟨d.levelOrder_rational h, d.order_good h⟩
  orbit := theoremOrbit
  degrees := propositionDegrees
  parity := corollaryParity
  central K _ _ _ := centralDescent K
  examples := CharTwo.examples
  highest := CharTwo.highestTheorem
  family_fields := CharTwo.familyFieldsTheorem.{v}

end CharTwo
#print axioms CharTwo.consequences
