import PhaseTwo.ManuscriptChowBoundary
import PhaseTwo.ManuscriptChowDescent
import PhaseTwo.ManuscriptChowGenerate
import Mathlib.Data.ZMod.Basic

/-!
# Degree modulo two on the cubical Chow group
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial
variable [Infinite F] [CharP F 2] {a b : F} {I J : Ideal (Three a b)}
    [Module.Finite F (Three a b ⧸ I)] [Module.Finite F (Three a b ⧸ J)]

theorem joined_degree (ha : PurelyInsepQuadFormAniso a b) (h : Joined F I J) :
    (finrank F (Three a b ⧸ I) : ZMod 2) = finrank F (Three a b ⧸ J) := by
  obtain ⟨B,_,_,r,t,g,e₀,e₁⟩ := h
  let : Algebra F[X] B := (aeval (R := F) t).toAlgebra
  let : IsScalarTower F F[X] B := IsScalarTower.of_algebraMap_eq
    fun c => ((aeval (R := F) t).commutes c).symm
  have ht : algebraMap F[X] B X = t := aeval_X t
  have hg := generated_poly (r := r) g ht
  let := poly_finite hg
  let : IsTorsionFree F[X] (B ⧸ trim F B) := by
    apply trim_free
    intro c hc
    rw [delta_X ht]
    rcases hc with rfl|rfl
    · exact e₀.regular
    exact e₁.regular
  have hf : ∀ c : F, c = 0 ∨ c = 1 → FiniteAt F (algebraMap F[X] B (X - C c)) := by
    intro c hc
    rw [delta_X ht]
    rcases hc with rfl|rfl
    · exact e₀.finite
    exact e₁.finite
  let f := (Ideal.Quotient.mkₐ F (trim F B)).comp r
  have hs : threefold a b (f ∘ universal a b) = 0 := by
    rw [← threefold_map,universal_relation,map_zero]
  rw [ZMod.natCast_eq_natCast_iff',e₀.trimDim ht (Or.inl rfl),e₁.trimDim ht (Or.inr rfl)]
  exact family_parity (trim_algebraic hf) ha hs (poly_quot hg (trim F B))

theorem degree_mod_two (ha : PurelyInsepQuadFormAniso a b) :
    ∃ φ : CH₀ F (Three a b) →ₗ[ℤ] ZMod 2, ∀ I (h : Module.Finite F (Three a b ⧸ I)),
      φ (pointClass F I h) = finrank F (Three a b ⧸ I) := by
  refine descend F (zeroBounds F (Three a b)) (fun I _ => (finrank F (Three a b ⧸ I) : ZMod 2))
    ?_ ?_ ?_
  · intro I _ he
    change I = ⊤ at he
    subst I
    let : Subsingleton (Three a b ⧸ (⊤ : Ideal (Three a b))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [finrank_zero_of_subsingleton,Nat.cast_zero]
  · intro I x h _ _
    let : Module.Finite F (Three a b ⧸ I) := h
    rw [length_split F I x,Nat.cast_add]
  · intro I J h g e
    let : Module.Finite F (Three a b ⧸ I) := h
    let : Module.Finite F (Three a b ⧸ J) := g
    exact joined_degree ha e

end
end PhaseTwo.ManuscriptChow
