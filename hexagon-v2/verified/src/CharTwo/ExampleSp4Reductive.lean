import CharTwo.ExampleSp4Smooth
import CharTwo.ExampleSp4Connected
import CharTwo.ExampleSp4Radical
import CharTwo.SmoothDomain
import CharTwo.FunctorTheorems

/-!
# Reductivity, noncommutativity, and Theorem A for `Sp₄`
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K]

theorem noncommutative : ∃ x y : (group K).Point K, x * y ≠ y * x := by
  let f := (points K K).symm
  refine ⟨f (transvec ![1, 0, 0, 0] 1), f (transvec ![0, 1, 0, 0] 1),
    fun he => noncommuting (R := K) (f.injective ?_)⟩
  rw [map_mul, map_mul, he]

variable [CharP K 2]

theorem functor_reductive : (matrices K).Reductive where
  smooth := smooth K
  connected L _ _ _ := connected K (L := L)
  radical := by
    intro L _ _ _ U hn _ _ hu
    let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    exact trivial_radical (L := L) U hn hu

theorem reductive : (group K).Reductive :=
  (coordinates K).reductive_iff.mp (functor_reductive K)

theorem domain : IsDomain (Coord K) := (reductive K).domain

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (coordinates K).theoremA (functor_reductive K)

end
end CharTwo.Sp4
