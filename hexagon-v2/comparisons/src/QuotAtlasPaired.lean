import QuotAtlasConclusion
import PhaseTwo.ManuscriptOrbitCover

/-!
Construct the two quotients in Theorem 8.6 in the actual untwists.
Only a point of the square-zero cone is supplied. The moved rows are
obtained from the release and the projections retain the original marks.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration PhaseTwo.Orbit PhaseTwo.Rep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {D n : ℕ} {g : G.Point K}

abbrev firstRoot (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K) :=
  Y.orbitRoot y (AlgHom.id K Y.firstInvariants) red.smooth

abbrev lieRoot (red : G.Reductive) (x : Null G) :=
  firstRoot red (lieAct red x) (atRep x.property)

abbrev groupRoot (red : G.Reductive) (x : Null G) :=
  firstRoot red (groupAction red x) (groupPoint red x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem move_eq (Y : G.AlgebraAction B) (y : B →ₐ[K] K) (g : G.Point K) :
    move Y y g = y.comp (Y.act g⁻¹) := AlgHom.ext (Y.orbitAt_eval y g)

theorem first_quotient [Algebra.FiniteType K B] (red : G.Reductive)
    (r : Y.OrbitRow (move Y y g) (AlgHom.id K Y.firstInvariants) F D)
    (hr : Module.finrank K (Y.orbitDifferential (move Y y g)).range + n = D) :
    QuotientConclusion Y y (firstUntwist Y red.smooth) (firstRoot red Y y) n :=
  construct red (move_eq Y y g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth) hr

theorem paired_rows (red : G.Reductive) (d : F.Data) (x : Null G) :
    let L := lieAct red x
    let H := groupAction red x
    ∃ (g : G.Point K) (D n : ℕ),
      L.OrbitRow (move L (atRep x.property) g) (AlgHom.id K L.firstInvariants) F D ∧
      Module.finrank K (L.orbitDifferential (move L (atRep x.property) g)).range + n = D ∧
      H.OrbitRow (move H (groupPoint red x) g) (AlgHom.id K H.firstInvariants) F D ∧
      Module.finrank K (H.orbitDifferential (move H (groupPoint red x) g)).range + n = D := by
  obtain ⟨g,_,_,_,h⟩ := PhaseTwo.ManuscriptOrbit.covers red d x
  obtain ⟨_,_,_,_,_,_,_,hl,hg⟩ := h
  exact ⟨g,_,_,hl.row,hl.rank,hg.row,hg.rank⟩

theorem ambient_lie (red : G.Reductive) (x : Null G) :
    (lieAct red x).schemeStabilizer (atRep x.property) =
      (G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property) :=
  equations_ext (PhaseTwo.CReview.stabilizer_model (G.separating_of_smooth red.smooth)
    (cone_model red.smooth x.property))

theorem ambient_group (red : G.Reductive) (x : Null G) :
    (groupAction red x).schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (atE red x) :=
  equations_ext (PhaseTwo.CReview.stabilizer_model (G.separating_of_smooth red.smooth)
    (group_model red x))

theorem paired_reduction (red : G.Reductive) (x : Null G) :
    reduced (groupAction red x) (groupPoint red x) =
      reduced (lieAct red x) (atRep x.property) :=
  congrArg (fun H : Subgroup (G.Point K) => (Hull.immersion H).equations) (stabilizer_close red x)

theorem lie_stabilizer (red : G.Reductive) (x : Null G)
    {S : Type} [CommRing S] [Algebra K S] (t : G.Point S) :
    t ∈ ((lieAct red x).schemeStabilizer (atRep x.property)).points S ↔
      G.adj t⁻¹ (G.scalarLie S x.val) = G.scalarLie S x.val := by
  rw [ambient_lie]
  exact cone_stabilizer_test red.smooth x.val x.property t

theorem group_stabilizer (red : G.Reductive) (x : Null G)
    {S : Type} [CommRing S] [Algebra K S] (t : G.Point S) :
    t ∈ ((groupAction red x).schemeStabilizer (groupPoint red x)).points S ↔
      t * base S (expPoint red x).val * t⁻¹ = base S (expPoint red x).val := by
  rw [ambient_group]
  exact involution_stabilizer_test _ (expPoint red x).property red.smooth t

theorem paired_quotients (red : G.Reductive) (d : F.Data) (x : Null G) :
    let L := lieAct red x
    let H := groupAction red x
    L.firstInvariants = L.lieInvariants ∧ H.firstInvariants = H.lieInvariants ∧
    reduced H (groupPoint red x) = reduced L (atRep x.property) ∧
    ∃ n : ℕ, QuotientConclusion L (atRep x.property) (firstUntwist L red.smooth)
        (lieRoot red x) n ∧
      QuotientConclusion H (groupPoint red x) (firstUntwist H red.smooth) (groupRoot red x) n := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,n,hl,rl,hg,rg⟩ := paired_rows red d x
  exact ⟨(lieAct red x).first_eq_lie,(groupAction red x).first_eq_lie,paired_reduction red x,
    n,first_quotient red hl rl,first_quotient red hg rg⟩

/-- The group-side parameter is an arbitrary involution point, including 1. -/
theorem any_involution (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x : Null G := psiPoint red t
    let H := groupAction red x
    expPoint red x = t ∧
    H.schemeStabilizer (groupPoint red x) =
      (G.involutionAction red.smooth).schemeStabilizer (involutionEval t.val t.property) ∧
    (∃ n : ℕ, QuotientConclusion H (groupPoint red x) (firstUntwist H red.smooth)
      (groupRoot red x) n) := by
  intro x H
  have ht : expPoint red x = t := expPoint_psiPoint red t
  obtain ⟨_,_,_,n,_,h⟩ := paired_quotients red d x
  refine ⟨ht,?_,n,h⟩
  exact (ambient_group red x).trans (congrArg (fun w : {t : G.Point K // t^2 = 1} =>
    (G.involutionAction red.smooth).schemeStabilizer (involutionEval w.val w.property)) ht)

#print axioms paired_rows
#print axioms lie_stabilizer
#print axioms group_stabilizer
#print axioms paired_quotients
#print axioms any_involution

end
end QuotAtlas
