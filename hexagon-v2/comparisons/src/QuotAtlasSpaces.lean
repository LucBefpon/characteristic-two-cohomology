import QuotAtlasSpaceAction
import QuotAtlasLocalApplications

/-! Both printed applications with their constructed map of locally
ringed spaces, action, finite triangle, quotient and splitting. -/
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

def DenseSpaces (red : G.Reductive) (d : F.Data) : Prop :=
  letI := red.domain
  let X := G.tateUntwist red.smooth
  ∃ (C : Untwist K G.T →+ Untwist K G.T) (_ : d.RootGroups),
    Atlas.Splitting d X C ∧ ∀ p : d.RootGroups, ∃ hn : p.n^2 = 1,
      let Y := G.involutionAction red.smooth
      let y := involutionEval p.n hn
      let j := tateRoot red hn
      let x := psiPoint red ⟨p.n,hn⟩
      Chart p X (G.σ.comp j) ∧ QuotientConclusion Y y X j d.f ∧
      SpaceConclusion Y y X j d.f ∧ QuotientSplitting red d X j C ∧
      Embeddings red d X j C (splittingOnly X) ∧
      DenseIn red hn d.f Y y (involutionV red) ∧
      DenseIn red hn d.f (G.coneAction red.smooth) (coneEval x.val x.property) (coneV red)

theorem lemma8_1_spaces (red : G.Reductive) (d : F.Data) : DenseSpaces red d := by
  let := red.domain
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨C,p₀,hc,hp⟩ := lemma8_1_local red d
  refine ⟨C,p₀,hc,fun p => ?_⟩
  obtain ⟨hn,chart,q,s,emb⟩ := hp p
  obtain ⟨_,row,hr⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  exact ⟨hn,chart,q,root_space red h row G.tateAction (G.tate_factors red.smooth)
    (G.evalT_rational red.smooth) hr,s,emb,(dense_both red p).choose_spec⟩

def OrbitSpace (red : G.Reductive) (d : F.Data) (Y : G.AlgebraAction B)
    (y : B →ₐ[K] K) (n : ℕ) : Prop :=
  letI := red.domain
  LocalConclusion red d Y y n ∧
    SpaceConclusion Y y (firstUntwist Y red.smooth) (firstRoot red Y y) n

theorem apply_space [Algebra.FiniteType K B] (red : G.Reductive)
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {g : G.Point K} {D n : ℕ}
    (r : Y.OrbitRow (move Y y g) (AlgHom.id K Y.firstInvariants) F D)
    (hr : Module.finrank K (Y.orbitDifferential (move Y y g)).range + n = D)
    (ha : OrbitComparison red d (firstUntwist Y red.smooth)) :
    OrbitSpace red d Y y n :=
  ⟨apply_local red r hr ha,root_space red (move_eq Y y g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth) hr⟩

def PairSpaces (red : G.Reductive) (d : F.Data) (x : Null G) : Prop :=
  let L := lieAct red x
  let H := groupAction red x
  L.schemeStabilizer (atRep x.property) =
    (G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property) ∧
  H.schemeStabilizer (groupPoint red x) =
    (G.involutionAction red.smooth).schemeStabilizer (atE red x) ∧
  reduced H (groupPoint red x) = reduced L (atRep x.property) ∧
  ∃ n : ℕ, OrbitSpace red d L (atRep x.property) n ∧
    OrbitSpace red d H (groupPoint red x) n

theorem theorem8_6_spaces (red : G.Reductive) (d : F.Data) (x : Null G) :
    PairSpaces red d x := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,n,hl,rl,hg,rg⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨ambient_lie red x,ambient_group red x,paired_reduction red x,n,
    apply_space red hl rl al,apply_space red hg rg ag⟩

def GroupSpace (red : G.Reductive) (d : F.Data) (t : {t : G.Point K // t^2 = 1}) : Prop :=
  let x := psiPoint red t
  let H := groupAction red x
  expPoint red x = t ∧
  H.schemeStabilizer (groupPoint red x) =
    (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
  ∃ n : ℕ, OrbitSpace red d H (groupPoint red x) n

theorem theorem8_6_group_spaces (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) : GroupSpace red d t := by
  obtain ⟨ht,hs,_⟩ := any_involution red d t
  obtain ⟨_,_,_,n,_,h⟩ := theorem8_6_spaces red d (psiPoint red t)
  exact ⟨ht,hs,n,h⟩

/-- No flag, root datum, orbit representative, or embedding is required
to produce the source objects and the statements on all targets. -/
theorem all_spaces (red : G.Reductive) :
    ∃ (F : G.Flag) (d : F.Data), DenseSpaces red d ∧ (∀ x : Null G, PairSpaces red d x) ∧
      ∀ t : {t : G.Point K // t^2 = 1}, GroupSpace red d t := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ⟨F,d,lemma8_1_spaces red d,theorem8_6_spaces red d,theorem8_6_group_spaces red d⟩

#print axioms lemma8_1_spaces
#print axioms theorem8_6_spaces
#print axioms theorem8_6_group_spaces
#print axioms all_spaces

end
end QuotAtlas
