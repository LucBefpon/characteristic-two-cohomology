import QuotAtlasMain
import QuotAtlasSpaceRecover
import QuotAtlasBorel

/-! Unconditional applications of the coset, torsor and uniqueness
results. Alternate presentations are only quantified in the conclusions.
The source is constructed before comparing with any other quotient. -/
namespace QuotAtlas
open Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Highest
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Rep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {D : ℕ}

def Canonical (red : G.Reductive) (J : G.SubgroupEquations)
    (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  letI := red.domain
  Recover J X j ∧ SpaceRecover J X j

theorem root_canonical [Algebra.FiniteType K B] (red : G.Reductive)
    (e : z = y.comp (Y.act u⁻¹)) (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Canonical red (reduced Y y) (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) := by
  let := red.domain
  have h := root_quotient red e row Z hf he
  have hb := root_functions red e row Z hf he
  exact ⟨recover h (root_equivariant red.smooth Z hf he) hb,
    space_recover h (root_equivariant red.smooth Z hf he) hb⟩

theorem dense_canonical (red : G.Reductive) (p : d.RootGroups) :
    ∃ hn : p.n ^ 2 = 1,
      let Y := G.involutionAction red.smooth
      let y := involutionEval p.n hn
      let j := tateRoot red hn
      Canonical red (reduced Y y) (G.tateUntwist red.smooth) j ∧
      Hull.ideal F.plus ⊔ (reduced Y y).ideal = Hull.ideal (T₀ d) ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (b : G.Point S),
        b ∈ ((Hull.incl F.plus).point (R := S)).range →
        (b.eval.comp j = (1 : G.Point S).eval.comp j ↔
          b ∈ ((Hull.incl (T₀ d)).point (R := S)).range) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,row,_⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  exact ⟨hn,root_canonical red h row G.tateAction (G.tate_factors red.smooth)
    (G.evalT_rational red.smooth),dense_borel_ideal red p hn,dense_borel_coordinates red p hn⟩

def OriginalCanonical (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K) : Prop :=
  Canonical red (reduced Y y) (firstUntwist Y red.smooth) (firstRoot red Y y)

theorem first_canonical [Algebra.FiniteType K B] (red : G.Reductive)
    (r : Y.OrbitRow (move Y y u) (AlgHom.id K Y.firstInvariants) F D) :
    OriginalCanonical red Y y :=
  root_canonical red (move_eq Y y u) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth)

theorem paired_canonical (red : G.Reductive) (d : F.Data) (x : Null G) :
    OriginalCanonical red (lieAct red x) (atRep x.property) ∧
    OriginalCanonical red (groupAction red x) (groupPoint red x) := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,hl,_,hg,_⟩ := paired_rows red d x
  exact ⟨first_canonical red hl,first_canonical red hg⟩

theorem involution_canonical (red : G.Reductive) (d : F.Data)
    (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    expPoint red x = t ∧ OriginalCanonical red (groupAction red x) (groupPoint red x) :=
  ⟨expPoint_psiPoint red t,(paired_canonical red d (psiPoint red t)).2⟩

#print axioms root_canonical
#print axioms dense_canonical
#print axioms paired_canonical
#print axioms involution_canonical

end
end QuotAtlas
