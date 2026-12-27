import QuotAtlasApplications
import QuotAtlasEmbeddings
import QuotAtlasBoth

/-!
Applications with only the local descriptions of the target immersion.
The construction of the open, coordinates, quotient and splitting is
independent of all targets. The product maps and their closed points are
tested on the supplied embedding.
-/
namespace QuotAtlas
open Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem lemma8_1_local (red : G.Reductive) (d : F.Data) :
    let X := G.tateUntwist red.smooth
    ∃ (C : Untwist K G.T →+ Untwist K G.T) (_ : d.RootGroups),
      Atlas.Splitting d X C ∧ ∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
        let Y := G.involutionAction red.smooth
        let y := involutionEval p.n hn
        let j := tateRoot red hn
        Chart p X (G.σ.comp j) ∧ QuotientConclusion Y y X j d.f ∧
        QuotientSplitting red d X j C ∧ Embeddings red d X j C (splittingOnly X) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨C,p₀,hc,ha,hp⟩ := lemma8_1 red d
  refine ⟨C,p₀,hc,fun p => ?_⟩
  obtain ⟨hn,_,_,chart,q,s⟩ := hp p
  obtain ⟨_,row,_⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  exact ⟨hn,chart,q,s,root_embeddings red h row G.tateAction
    (G.tate_factors red.smooth) (G.evalT_rational red.smooth) ha
    (no_additional (simultaneous red hc))⟩

/-- The output includes the orbit conclusions on the very same action
as the canonical operator, on every eligible target. -/
def LocalConclusion (red : G.Reductive) (d : F.Data)
    (Y : G.AlgebraAction B) (y : B →ₐ[K] K) (n : ℕ) : Prop :=
  let X := firstUntwist Y red.smooth
  let j := firstRoot red Y y
  Y.firstInvariants = Y.lieInvariants ∧ QuotientConclusion Y y X j n ∧
  ∃ C : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants,
    Atlas.Splitting d X C ∧ QuotientSplitting red d X j C ∧ Embeddings red d X j C (orbits X)

theorem apply_local [Algebra.FiniteType K B] (red : G.Reductive)
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {g : G.Point K} {D n : ℕ}
    (r : Y.OrbitRow (move Y y g) (AlgHom.id K Y.firstInvariants) F D)
    (hr : Module.finrank K (Y.orbitDifferential (move Y y g)).range + n = D)
    (ha : OrbitComparison red d (firstUntwist Y red.smooth)) :
    LocalConclusion red d Y y n := by
  obtain ⟨hy,hq,ho,C,hc,hg,hs⟩ := apply_at_mark red r hr ha
  exact ⟨hy,hq,C,hc,hs,root_embeddings red (move_eq Y y g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth) hg ho⟩

theorem theorem8_6_local (red : G.Reductive) (d : F.Data) (x : Null G) :
    let L := lieAct red x
    let H := groupAction red x
    reduced H (groupPoint red x) = reduced L (atRep x.property) ∧
    ∃ n : ℕ, LocalConclusion red d L (atRep x.property) n ∧
      LocalConclusion red d H (groupPoint red x) n := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,n,hl,rl,hg,rg⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨paired_reduction red x,n,apply_local red hl rl al,apply_local red hg rg ag⟩

theorem theorem8_6_group_local (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    let H := groupAction red x
    expPoint red x = t ∧
    H.schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
    ∃ n : ℕ, LocalConclusion red d H (groupPoint red x) n := by
  obtain ⟨ht,hs,_⟩ := any_involution red d t
  obtain ⟨_,n,_,h⟩ := theorem8_6_local red d (psiPoint red t)
  exact ⟨ht,hs,n,h⟩

#print axioms lemma8_1_local
#print axioms theorem8_6_local
#print axioms theorem8_6_group_local

end
end QuotAtlas
