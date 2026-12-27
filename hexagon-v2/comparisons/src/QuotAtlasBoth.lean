import QuotAtlasReindex

/-! The same dense quotient in both choices V of Lemma 8.1. In both
presentations the lower projection goes to the n-orbit in involutions. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo PhaseTwo.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [IsAlgClosed K] in
theorem coneV_eq (red : G.Reductive) :
    coneV red = untwistIso ((splitting red).symm.trans red.extEvaluation) := by
  apply AlgEquiv.ext
  intro v
  exact (Untwist.of K _).symm.injective (coneV_apply red v)

theorem cone_mark (red : G.Reductive) (t : {t : G.Point K // t^2 = 1}) :
    let x := psiPoint red t
    (firstRoot red (G.coneAction red.smooth) (coneEval x.val x.property)).comp
      (coneV red).toAlgHom = tateRoot red t.property := by
  have ht : atE red (psiPoint red t) = involutionEval t.val t.property :=
    congrArg (fun a : {a : G.Point K // a^2 = 1} => involutionEval a.val a.property)
      (expPoint_psiPoint red t)
  intro x
  rw [←ambient_pull,show atE red x = _ from ht,dense_pull]

def DenseIn (red : G.Reductive) {n : G.Point K} (hn : n^2 = 1) (f : ℕ)
    {B : Type} [CommRing B] [Algebra K B] (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (k : Untwist K G.T ≃ₐ[K] Untwist K X.firstInvariants) : Prop :=
  let Y := G.involutionAction red.smooth
  let j := firstRoot red X x
  X.firstInvariants = X.lieInvariants ∧
  QuotientConclusion Y (involutionEval n hn) (firstUntwist X red.smooth) j f ∧
  Matched (G.tateUntwist red.smooth) (firstUntwist X red.smooth) (tateRoot red hn) j k

theorem dense_both (red : G.Reductive) (p : d.RootGroups) :
    ∃ hn : p.n^2 = 1,
      let t : {t : G.Point K // t^2 = 1} := ⟨p.n,hn⟩
      let x := psiPoint red t
      DenseIn red hn d.f (G.involutionAction red.smooth) (involutionEval p.n hn)
        (involutionV red) ∧
      DenseIn red hn d.f (G.coneAction red.smooth) (coneEval x.val x.property) (coneV red) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,row,hr⟩ := dense_row red p
  let t : {t : G.Point K // t^2 = 1} := ⟨p.n,hn⟩
  refine ⟨hn,⟨(G.involutionAction red.smooth).first_eq_lie,?_⟩,
    ⟨(G.coneAction red.smooth).first_eq_lie,?_⟩⟩
  · exact reindex (Z := G.tateAction) (hf := G.tate_factors red.smooth)
      (L := firstAction (G.involutionAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := red.tateEvaluation)
      red row (G.evalT_rational red.smooth) (involutionV_equivariant red) hr (dense_pull red hn)
  · have he : (G.tateUntwist red.smooth).Equivariant (firstUntwist (G.coneAction red.smooth)
        red.smooth) (coneV red).toAlgHom := coneV_equivariant red
    have hm := cone_mark red t
    rw [coneV_eq] at he hm ⊢
    exact reindex (Z := G.tateAction) (hf := G.tate_factors red.smooth)
      (L := firstAction (G.coneAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := (splitting red).symm.trans red.extEvaluation)
      red row (G.evalT_rational red.smooth) he hr hm

#print axioms cone_mark
#print axioms dense_both

end
end QuotAtlas
