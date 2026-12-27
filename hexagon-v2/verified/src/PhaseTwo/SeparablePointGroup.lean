import PhaseTwo.SeparablePointDescent
import PhaseTwo.SplitOpen
import CharTwo.TowerGroup
import CharTwo.IntegralPower

/-! # Density of ground points over a purely inseparable algebraic closure -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A} [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]

omit [CharP L 2] [IsAlgClosed L] in
theorem pure [CharP K 2] [IsPurelyInseparable K L] : Pure K L :=
  fun x => IsPurelyInseparable.pow_mem K 2 x

theorem Pure.infinite [CharP K 2] (h : Pure K L) : Infinite K := by
  constructor
  intro hfin
  have he : Function.Surjective (algebraMap K L) := by
    intro x
    obtain ⟨n,k,hk⟩ := h x
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective (iterateFrobenius_inj K 2 n) k
    refine ⟨u,iterateFrobenius_inj L 2 n ?_⟩
    rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← hk,← hu,iterateFrobenius_def]
  let := Finite.of_surjective _ he
  exact not_finite L

omit [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L] in
theorem lift_point (x : G.Point L) (h : ∀ a, ∃ k : K, algebraMap K L k = x.eval a) :
    ∃ y : G.Point K, Point.extend (Algebra.ofId K L) y = x := by
  let i := Algebra.ofId K L
  let e := AlgEquiv.ofInjective i i.injective
  let f := x.eval.codRestrict i.range h
  refine ⟨⟨e.symm.toAlgHom.comp f⟩,Point.ext (AlgHom.ext fun a => ?_)⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f a))

theorem group_dense [CharP K 2] (h : Pure K L) (red : G.Reductive)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∃ y : G.Point K, Point.extend (Algebra.ofId K L) y = G.restrictPoint L L x := by
  let := h.infinite
  let Y := G.extendField L
  let := (red.extendField L).domain
  let := Y.finite_lie
  let z := (1 : Y.Point L)
  let : Module.Finite L (tangentSpace z.eval) :=
    Module.Finite.of_surjective (tangentTranslate z).toLinearMap (tangentTranslate z).surjective
  obtain ⟨x,hx,hg⟩ := dense h z.eval (red.extendField L).smooth ha
  exact ⟨⟨x⟩,hx,lift_point _ hg⟩

end
end PhaseTwo.SeparablePoint
