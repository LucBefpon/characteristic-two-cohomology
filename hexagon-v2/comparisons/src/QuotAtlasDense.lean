import QuotAtlasConclusion
import PhaseTwo.TraceOrbit

/-!
The dense quotient of Lemma 8.1. The chart in the trace argument uses
inversion. The map to the right-invariant functions is the actual
square root of pullback along g ↦ g n g⁻¹.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.Extension.Splitting
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data PhaseTwo.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

abbrev tateRoot (red : G.Reductive) {n : G.Point K} (hn : n^2 = 1) :=
  (G.involutionAction red.smooth).orbitRoot (involutionEval n hn)
    red.tateEvaluation.toAlgHom red.smooth

theorem dense_row (red : G.Reductive) (p : d.RootGroups) :
    ∃ hn : p.n^2 = 1,
      (G.involutionAction red.smooth).OrbitRow (involutionEval p.n hn)
        red.tateEvaluation.toAlgHom F d.D ∧
      Module.finrank K ((G.involutionAction red.smooth).orbitDifferential
        (involutionEval p.n hn)).range + d.f = d.D := by
  let r : d.CascadeParameters := ⟨p.member⟩
  obtain ⟨hn,_,o,m,_⟩ := (d.degrees red).both r (r.negative red)
  exact ⟨hn,o.group,m.group.rank ▸ Nat.sub_add_cancel d.f_le_D⟩

theorem tate_square (red : G.Reductive) {n : G.Point K} (hn : n^2 = 1)
    {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (a : Untwist K G.T) :
    (g.eval (tateRoot red hn a))^2 =
      (g.eval.comp ((G.involutionAction red.smooth).orbitAt (involutionEval n hn)))
        (G.evalT (Untwist.val a)) := by
  rw [←map_pow,tateRoot,orbitRoot_sq]
  rfl

theorem inverse_chart (red : G.Reductive) (p : d.RootGroups) (hn : p.n^2 = 1) :
    Chart p (G.tateUntwist red.smooth) (G.σ.comp (tateRoot red hn)) := by
  obtain ⟨_,r,_⟩ := dense_row red p
  let i := tateRoot red hn
  have hinj : Function.Injective i :=
    orbitRoot_injective _ _ _ red.smooth r.bounds.detect
  have hr : i.range = G.rightInvariants ((G.involutionAction red.smooth).stabilizer
      (involutionEval p.n hn)) := r.bounds.root_range red.smooth
  have hr' (a : A) : a ∈ (G.σ.comp i).range ↔ G.σ a ∈ i.range := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(G.involutive _).symm⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(congrArg G.σ hx).trans (G.involutive a)⟩
  refine ⟨G.involutive.injective.comp hinj,?_,?_⟩
  · intro g x
    have he : i ((G.tateUntwist red.smooth).act g x) = G.regularL g (i x) :=
      orbitRoot_act _ _ _ red.smooth G.tateAction (G.tate_factors red.smooth)
        (G.evalT_rational red.smooth) g x
    exact (congrArg G.σ he).trans (G.regular_inv g _)
  intro a
  rw [show G.σ.comp (tateRoot red hn) = G.σ.comp i from rfl,hr',hr]
  constructor
  · intro ha g hg
    apply G.involutive.injective
    rw [G.regular_inv]
    exact ha g ((mem_involution_stabilizer_iff red.smooth hn g).mpr hg)
  · intro ha g hg
    exact (G.regular_inv g a).symm.trans
      (congrArg G.σ (ha g ((mem_involution_stabilizer_iff red.smooth hn g).mp hg)))

theorem tate_quotient (red : G.Reductive) (p : d.RootGroups) :
    ∃ hn : p.n^2 = 1,
      let Y := G.involutionAction red.smooth
      let y := involutionEval p.n hn
      let j := tateRoot red hn
      Y.BorelDetects y F ∧
      (∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S),
        g ∈ (Y.schemeStabilizer y).points S ↔ g * base S p.n * g⁻¹ = base S p.n) ∧
      Chart p (G.tateUntwist red.smooth) (G.σ.comp j) ∧
      QuotientConclusion Y y (G.tateUntwist red.smooth) j d.f := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,r,hr⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  exact ⟨hn,r.detects,fun g => involution_stabilizer_test p.n hn red.smooth g,
    inverse_chart red p hn,construct red h r G.tateAction (G.tate_factors red.smooth)
      (G.evalT_rational red.smooth) hr⟩

#print axioms dense_row
#print axioms tate_square
#print axioms inverse_chart
#print axioms tate_quotient

end
end QuotAtlas
