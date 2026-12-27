import CharTwo.RankMinor
import CharTwo.VertexOrbitRankMap
import CharTwo.LocalDifferentialCharacter

/-!
# Rank along a dense orbit

At every translate of a point, the matrix of values of Lie derivatives
is the same matrix after a reindexing by conjugation on the Lie algebra
and translation on regular functions. A maximal minor over the function
field has to survive at some translate by density.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Rank
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (Y : G.AlgebraAction R) (y : R →ₐ[K] K)


theorem translate_derivative (g : G.Point K) (i : G.lie) (x : R) :
    Y.act g (Y.rep.action i.val x) = Y.rep.action (localAd g i).val (Y.act g x) := by
  rw [Y.act_apply,Y.act_apply,localAd_dual]
  change Y.rep.action (G.pointDual g) (Y.rep.action i.val x) =
    Y.rep.action _ (Y.rep.action (G.pointDual g) x)
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    mul_assoc _ (G.pointDual _),← map_mul,inv_mul_cancel,map_one,mul_one]

def orbitEval (x : R) : Module.Dual K (LinearMap.range (Y.orbitDifferential y)) where
  toFun v := v.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharP K 2] [Algebra.FiniteType K A]

theorem orbit_minor :
    Minor (fun (i : G.lie) x => y (Y.rep.action i.val x))
      (Module.finrank K (LinearMap.range (Y.orbitDifferential y))) := by
  let := G.finite_lie
  apply minor_finrank (Y.orbitDifferential y).rangeRestrict (Y.orbitEval y)
  · rw [Set.range_eq_univ.mpr (Y.orbitDifferential y).surjective_rangeRestrict,Submodule.span_univ]
  · intro v hv
    exact Subtype.ext (LinearMap.ext hv)

theorem orbit_minor_le {n : ℕ} (h : Minor (fun (i : G.lie) x => y (Y.rep.action i.val x)) n) :
    n ≤ Module.finrank K (LinearMap.range (Y.orbitDifferential y)) := by
  let := G.finite_lie
  exact minor_le (Y.orbitDifferential y).rangeRestrict (Y.orbitEval y) h

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem generic_minor_iff {L : Type*} [Field L] (φ : R →+* L) (hi : Function.Injective φ)
    (dense : ∀ a, (∀ g : G.Point K, g.eval (Y.orbitAt y a) = 0) → a = 0)
    (n : ℕ) : Minor (fun (i : G.lie) x => φ (Y.rep.action i.val x)) n ↔
      Minor (fun (i : G.lie) x => y (Y.rep.action i.val x)) n := by
  let m (i : G.lie) (x : R) := Y.rep.action i.val x
  constructor
  · intro h
    let τ (g : G.Point K) := (g.eval.comp (Y.orbitAt y)).toRingHom
    obtain ⟨g,hg⟩ := Rank.specialize m φ τ (by
      intro a ha
      by_contra! he
      exact ha ((congrArg φ (dense a he)).trans (map_zero _))) h
    apply Minor.reindex (localAd g⁻¹) (Y.act g⁻¹)
    have eq (i : G.lie) (x : R) :
        τ g (m i x) = y (Y.rep.action (localAd g⁻¹ i).val (Y.act g⁻¹ x)) := by
      change g.eval (Y.orbitAt y _) = _
      rw [Y.orbitAt_eval,show m i x = Y.rep.action i.val x from rfl,Y.translate_derivative]
    simpa only [eq] using hg
  · intro h
    exact (Rank.specialize m y.toRingHom (fun _ : Unit => φ) (by
      intro a ha
      refine ⟨(),fun he => ha ?_⟩
      rw [hi (he.trans (map_zero φ).symm),map_zero]) h).choose_spec

end
end CharTwo.AffineGroup.AlgebraAction
