import CharTwo.ExampleSL3Smooth
import CharTwo.ExampleSL3Connected
import CharTwo.ExampleSL3Radical
import CharTwo.SmoothDomain
import CharTwo.FunctorTheorems

/-!
# Reductivity, noncommutativity, and universal theorems for SL₃
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
variable (K : Type) [Field K]

theorem noncommutative : ∃ x y : (group K).Point K, x * y ≠ y * x := by
  let f := (points K K).symm
  refine ⟨f (transvec (show (0 : Fin 3) ≠ 1 by decide) 1),
    f (transvec (show (1 : Fin 3) ≠ 0 by decide) 1),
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
end CharTwo.SL3
