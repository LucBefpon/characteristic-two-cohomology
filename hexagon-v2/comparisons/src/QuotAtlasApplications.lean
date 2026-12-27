import QuotAtlasDense
import QuotAtlasPaired
import QuotAtlasSplitting
import Char2AtlasExamples

/-! Numbered applications. There is no quotient, open, identification,
extension operator, or section comparison among the input data. -/
namespace QuotAtlas
open Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {K A B R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The same coordinate splitting works for every permitted choice of n. -/
theorem lemma8_1 (red : G.Reductive) (d : F.Data) :
    let X := G.tateUntwist red.smooth
    ∃ (C : Untwist K G.T →+ Untwist K G.T) (_ : d.RootGroups),
      Atlas.Splitting d X C ∧ GivenSheaf.All red d X C ∧
      ∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
        let Y := G.involutionAction red.smooth
        let y := involutionEval p.n hn
        let j := tateRoot red hn
        Y.BorelDetects y F ∧
        (∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S),
          g ∈ (Y.schemeStabilizer y).points S ↔ g * base S p.n * g⁻¹ = base S p.n) ∧
        Chart p X (G.σ.comp j) ∧ QuotientConclusion Y y X j d.f ∧
        QuotientSplitting red d X j C := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨p₀,_,C,_,hc,hs⟩ := Char2Atlas.lemma8_1 red d
  refine ⟨C,p₀,hc,GivenSheaf.descent red hc,fun p => ?_⟩
  obtain ⟨hn,hb,ht,hj,hq⟩ := tate_quotient red p
  obtain ⟨_,row,_⟩ := dense_row red p
  let := source_domain red row
  let := source_finite red row
  let := source_normal red row
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  exact ⟨hn,hb,ht,hj,hq,root_splitting red h row G.tateAction
    (G.tate_factors red.smooth) (G.evalT_rational red.smooth) hs.on_opens⟩

/-- Output statement for each orbit in Theorem 8.6. -/
def OrbitApplication (red : G.Reductive) (d : F.Data) (Y : G.AlgebraAction B)
    (y : B →ₐ[K] K) (n : ℕ) : Prop :=
  let X := firstUntwist Y red.smooth
  let j := firstRoot red Y y
  Y.firstInvariants = Y.lieInvariants ∧ QuotientConclusion Y y X j n ∧
  OrbitResults red X ∧
  ∃ C : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants,
    Atlas.Splitting d X C ∧ GivenSheaf.All red d X C ∧ QuotientSplitting red d X j C

theorem apply_at_mark [Algebra.FiniteType K B] (red : G.Reductive)
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {g : G.Point K} {D n : ℕ}
    (r : Y.OrbitRow (move Y y g) (AlgHom.id K Y.firstInvariants) F D)
    (hr : Module.finrank K (Y.orbitDifferential (move Y y g)).range + n = D)
    (ha : OrbitComparison red d (firstUntwist Y red.smooth)) :
    OrbitApplication red d Y y n := by
  let := source_domain red r
  let := source_finite red r
  let := source_normal red r
  obtain ⟨⟨C,hc,hs⟩,_,_,ho⟩ := ha
  exact ⟨Y.first_eq_lie,first_quotient red r hr,ho,C,hc,GivenSheaf.descent red hc,
    root_splitting red (move_eq Y y g) r (firstAction Y red.smooth)
      (first_factors Y red.smooth) (first_equivariant Y red.smooth) hs.on_opens⟩

theorem theorem8_6 (red : G.Reductive) (d : F.Data) (x : Null G) :
    let L := lieAct red x
    let H := groupAction red x
    L.schemeStabilizer (atRep x.property) =
      (G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property) ∧
    H.schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (atE red x) ∧
    reduced H (groupPoint red x) = reduced L (atRep x.property) ∧
    ∃ n : ℕ, OrbitApplication red d L (atRep x.property) n ∧
      OrbitApplication red d H (groupPoint red x) n := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,n,hl,rl,hg,rg⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨ambient_lie red x,ambient_group red x,paired_reduction red x,
    n,apply_at_mark red hl rl al,apply_at_mark red hg rg ag⟩

theorem theorem8_6_involution (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    let H := groupAction red x
    expPoint red x = t ∧
    H.schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
    ∃ n : ℕ, OrbitApplication red d H (groupPoint red x) n := by
  obtain ⟨ht,hs,_⟩ := any_involution red d t
  obtain ⟨_,_,_,n,_,h⟩ := theorem8_6 red d (psiPoint red t)
  exact ⟨ht,hs,n,h⟩

#print axioms lemma8_1
#print axioms theorem8_6
#print axioms theorem8_6_involution

end
end QuotAtlas
