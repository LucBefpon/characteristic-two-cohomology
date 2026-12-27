import QuotAtlasPresentations

/-! Numbered endpoints for the quotient comparison. Each source mark
is supplied in the notation of the paper. No quotient, open, invariant
ring identification, finite comparison or quotient action is input. -/
namespace QuotAtlas
open Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def AtMark (red : G.Reductive) (d : F.Data) (Y : G.AlgebraAction B)
    (y : B →ₐ[K] K) (n : ℕ) : Prop :=
  OrbitSpace red d Y y n ∧ OriginalDegree Y y (firstRoot red Y y) n

theorem at_mark [Algebra.FiniteType K B] (red : G.Reductive)
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {g : G.Point K} {D n : ℕ}
    (r : Y.OrbitRow (move Y y g) (AlgHom.id K Y.firstInvariants) F D)
    (hr : Module.finrank K (Y.orbitDifferential (move Y y g)).range + n = D)
    (ha : OrbitComparison red d (firstUntwist Y red.smooth)) :
    AtMark red d Y y n :=
  ⟨apply_space red r hr ha,root_degree red (move_eq Y y g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth) hr⟩

/-- Both placements in the ambient full untwists and the matching
isomorphism over the actual cup restriction maps. -/
def PairedAt (red : G.Reductive) (d : F.Data) (x : Null G) : Prop :=
  let L := lieAct red x
  let H := groupAction red x
  let l := atRep x.property
  let t := groupPoint red x
  L.schemeStabilizer l =
    (G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property) ∧
  H.schemeStabilizer t =
    (G.involutionAction red.smooth).schemeStabilizer (atE red x) ∧
  reduced H t = reduced L l ∧
  (InAmbient red (G.coneAction red.smooth) (coneEval x.val x.property)
    L l (quotient x.property) (cone_model red.smooth x.property).equiv ∧
   InAmbient red (G.involutionAction red.smooth) (atE red x)
    H t (groupRes red x) (group_model red x).equiv) ∧
  (∃! e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x),
    Matched (firstUntwist L red.smooth) (firstUntwist H red.smooth)
      (lieRoot red x) (groupRoot red x) e ∧ e.toAlgHom.comp (lieU red x) = groupU red x) ∧
  ∃ n : ℕ, AtMark red d L l n ∧ AtMark red d H t n

def InvolutionAt (red : G.Reductive) (d : F.Data) (t : {t : G.Point K // t^2 = 1}) : Prop :=
  let x := psiPoint red t
  let H := groupAction red x
  expPoint red x = t ∧
  H.schemeStabilizer (groupPoint red x) =
    (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
  ∃ n : ℕ, AtMark red d H (groupPoint red x) n

theorem lemma8_1_comparison (red : G.Reductive) (d : F.Data) :
    DenseSpaces red d ∧ ∀ p : d.RootGroups, DensePresentations red p :=
  ⟨lemma8_1_spaces red d,dense_presentations red⟩

theorem theorem8_6_comparison (red : G.Reductive) (d : F.Data) (x : Null G) :
    PairedAt red d x := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,n,hl,rl,hg,rg⟩ := paired_rows red d x
  obtain ⟨al,ag⟩ := Char2Atlas.theorem8_6 red d x
  exact ⟨ambient_lie red x,ambient_group red x,paired_reduction red x,both_ambient red d x,
    paired_iso red d x,n,at_mark red hl rl al,at_mark red hg rg ag⟩

theorem involution_comparison (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) : InvolutionAt red d t := by
  obtain ⟨ht,hs,_⟩ := any_involution red d t
  obtain ⟨_,_,_,_,_,n,_,h⟩ := theorem8_6_comparison red d (psiPoint red t)
  exact ⟨ht,hs,n,h⟩

/-- All source hypotheses come from G and the base field. In particular
the input list does not contain a flag, a row, or a coordinate isomorphism. -/
theorem comparison (red : G.Reductive) :
    ∃ (F : G.Flag) (d : F.Data),
      (DenseSpaces red d ∧ ∀ p : d.RootGroups, DensePresentations red p) ∧
      (∀ x : Null G, PairedAt red d x) ∧
      ∀ t : {t : G.Point K // t^2 = 1}, InvolutionAt red d t := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ⟨F,d,lemma8_1_comparison red d,theorem8_6_comparison red d,involution_comparison red d⟩

#print axioms lemma8_1_comparison
#print axioms theorem8_6_comparison
#print axioms involution_comparison
#print axioms comparison

end
end QuotAtlas
