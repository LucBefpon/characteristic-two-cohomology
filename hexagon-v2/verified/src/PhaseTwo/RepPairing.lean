import PhaseTwo.RepCoefficient

/-!
# Pulling a highest coefficient back to the cup ring

We use the actual canonical isomorphism and its evaluation formula.
The weight after inverse twist is the original dominant weight.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Symbol CharTwo.Highest CharTwo.Vertex
open Frontier.Tate

def fixed_to_cup (red : G.Reductive) (a : fixedRing G.σ.toRingHom) : G.H :=
  G.barExt.symm ((canonicalSplittingAlgClosed red).symm (Symbol.cls _ a))

theorem fixed_to_cup_eval (red : G.Reductive) (a : fixedRing G.σ.toRingHom) (x : Null G) :
    coneEval x.val x.property (G.evalH (fixed_to_cup red a)) =
      (expPoint red x).val.eval a.val := by
  have h := expPoint_eval red x (Symbol.cls G.σ.toRingHom a)
  rw [Reductive.tateEvaluation_fixed,involutionEval_restrict] at h
  exact h.symm

theorem cup_point_ext (red : G.Reductive) {a b : G.H}
    (h : ∀ x : Null G, coneEval x.val x.property (G.evalH a) =
      coneEval x.val x.property (G.evalH b)) : a = b := by
  let _ := ((theoremA K).at_group G red).cohomology_ring.domain
  apply (G.evalH_injective_iff.mpr inferInstance)
  obtain ⟨c,hc,_⟩ := reference_line red
  apply hc
  apply G.separating_of_smooth red.smooth
  intro g
  rw [pull_apply,pull_apply]
  exact h _

theorem fixed_to_cup_act (red : G.Reductive) (a : fixedRing G.σ.toRingHom)
    (g : G.Point K) (c : K) (h : G.conjugation.act g a.val = c • a.val) :
    G.cupAction.act g (fixed_to_cup red a) = c • fixed_to_cup red a := by
  apply cup_point_ext red
  intro x
  have he := coneEval_translate red.smooth x.val x.property g⁻¹ (tr x g⁻¹).property rfl
  rw [inv_inv] at he
  rw [← AlgebraAction.Equivariant.on_act (G.evalH_rational red.smooth),
    ← AlgHom.comp_apply,← he,fixed_to_cup_eval,map_smul,map_smul,fixed_to_cup_eval]
  have hg : (expPoint red (tr x g⁻¹)).val = g⁻¹ * (expPoint red x).val * g := by
    simpa only [tr,inv_inv] using expPoint_equivariant red g⁻¹ x
  rw [hg,← conjugate_at,Hom.point_eval,← G.conjugation_act,h,map_smul]

theorem detected_line (red : G.Reductive) (x : Null G) {μ : F.P} (hμ : d.Dominant μ)
    {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (hi : (expPoint red x).val⁻¹ = (expPoint red x).val) (hw : w μ = -μ) :
    ∃ v : (G.cupUntwist red.smooth).upperFixed F,
      v.val ∈ d.weight (G.cupUntwist red.smooth).rep μ ∧
      coneEval x.val x.property (G.evalH v.val.val) ≠ 0 := by
  obtain ⟨a,hu,ht,ha⟩ := fixed_coefficient red hμ hn hi hw
  let b := fixed_to_cup red a
  let v := Untwist.of K G.H b
  have hv : v ∈ (G.cupUntwist red.smooth).upperFixed F := by
    intro u hm
    have h : G.cupAction.act u b = b := by
      simpa only [one_smul] using fixed_to_cup_act red a u 1 (by rw [hu u hm,one_smul])
    change (G.cupAction.untwist red.smooth (G.cup_factors red.smooth)).act u v = v
    rw [AlgebraAction.untwist_act]
    exact congrArg (Untwist.of K G.H) h
  refine ⟨⟨v,hv⟩,?_,?_⟩
  · apply (d.untwist_eig G.cupAction red.smooth (G.cup_factors red.smooth) b μ).mpr
    apply (d.eig_iff G.cupAction.rep).mpr
    intro t
    rw [AlgebraAction.act_rep,character_add,Units.val_mul,← sq]
    exact fixed_to_cup_act red a _ _ (ht t)
  · change coneEval x.val x.property (G.evalH (fixed_to_cup red a)) ≠ 0
    rwa [fixed_to_cup_eval]


end PhaseTwo.Rep
