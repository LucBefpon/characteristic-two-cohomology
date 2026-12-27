import RatPull
import CharTwo.BarGradedCore
import CharTwo.DerivedAction

/-!
# Assembling the graded comparison as a k-algebra equivalence

The independent fixed-vector cup and unit already satisfy their
representative formulas. We use the release's ExternalPieces machinery
to assemble the finite-support sum and identify its multiplication.
-/

noncomputable section
namespace CharTwo.RatCoh.First
open AffineGroup
open scoped DirectSum
set_option autoImplicit false

section Sum
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (e : (⨁ n, V n) ≃ₗ[K] R)

private def parts (u : V 0) (hu : e (DirectSum.lof K ℕ V 0 u) = 1)
    (m : ∀ {p q}, V p → V q → V (p+q))
    (hm : ∀ {p q} (x : V p) (y : V q),
      e (DirectSum.lof K ℕ V (p+q) (m x y)) =
        e (DirectSum.lof K ℕ V p x) * e (DirectSum.lof K ℕ V q y)) :
    ExternalPieces K R V where
  inc i := e.toLinearMap.comp (DirectSum.lof K ℕ V i)
  inj i := e.injective.comp (Function.LeftInverse.injective
    (g := DirectSum.component K ℕ V i) (f := DirectSum.lof K ℕ V i) (fun x => by
      rw [DirectSum.component.of]; simp))
  proj i := (e.toLinearMap.comp ((DirectSum.lof K ℕ V i).comp
    ((DirectSum.component K ℕ V i).comp e.symm.toLinearMap))).toAddMonoidHom
  proj_same i x := by
    change e (DirectSum.lof K ℕ V i (DirectSum.component K ℕ V i
      (e.symm (e (DirectSum.lof K ℕ V i x))))) = e (DirectSum.lof K ℕ V i x)
    rw [LinearEquiv.symm_apply_apply, DirectSum.component.of]
    simp
  proj_other := by
    intro i j h x
    change e (DirectSum.lof K ℕ V i (DirectSum.component K ℕ V i
      (e.symm (e (DirectSum.lof K ℕ V j x))))) = 0
    rw [LinearEquiv.symm_apply_apply, DirectSum.component.of, dite_eq_right (Ne.symm h),
      map_zero, map_zero]
  unit_mem := ⟨u, hu⟩
  mul_mem x y := ⟨m x y, hm x y⟩
  span := by
    intro P h₀ hadd hs r
    obtain ⟨x, rfl⟩ := e.surjective r
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact h₀
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | of i a => exact hs i a

end Sum

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  (G : AffineGroup K A) {L : AffineGroup K B}
attribute [local instance] finite_first finite_dist

abbrev groups := H G.firstGroup

def pieces : ExternalPieces K G.FirstExt (groups G) :=
  parts (comparisonSum G) (oneClass G.firstGroup)
    ((comparisonSum_apply G _ _).trans (comparison_unit G))
    (fun {_ _} x y => cup G.firstGroup x y) (fun {_ _} x y => comparisonSum_cup G x y)

scoped instance gradedRing : DirectSum.GCommRing (groups G) := (pieces G).gradedRing

scoped instance gradedCommSemiring : DirectSum.GCommSemiring (groups G) :=
  (gradedRing G).toGCommSemiring

scoped instance gradedAlgebra : DirectSum.GAlgebra K (groups G) := (pieces G).gradedAlgebra

abbrev Total := ⨁ n, groups G n

scoped instance totalRing : CommRing (Total G) := DirectSum.commRing (groups G)

def algebraComparison : Total G ≃ₐ[K] G.FirstExt := (pieces G).equiv

theorem algebraComparison_apply (n : ℕ) (x : groups G n) :
    algebraComparison G (summand G n x) = (comparison G n x).val :=
  ((pieces G).equiv_of n x).trans (comparisonSum_apply G n x)

theorem algebraComparison_eq (x : Total G) : algebraComparison G x = comparisonSum G x := by
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | of i y => exact (pieces G).equiv_of i y

theorem summand_one : summand G 0 (oneClass G.firstGroup) = (1 : Total G) :=
  (algebraComparison G).injective ((algebraComparison_apply G _ _).trans
    ((comparison_unit G).trans (map_one _).symm))

/-- Multiplication is the cup product calculated by applying any lift
to the second fixed cocycle. -/
theorem summand_mul {p q : ℕ} (x : groups G p) (y : groups G q) :
    (summand G p x : Total G) * summand G q y =
      summand G (p+q) (cup G.firstGroup x y) := by
  apply (algebraComparison G).injective
  exact (map_mul (algebraComparison G) _ _).trans
    ((congrArg₂ (· * ·) (algebraComparison_apply G _ x) (algebraComparison_apply G _ y)).trans
      (((algebraComparison_apply G _ _).trans (comparison_cup G x y))).symm)

theorem algebraComparison_degree (n : ℕ) (x : Total G) :
    algebraComparison G x ∈ G.FirstExtq n ↔ x ∈ LinearMap.range (summand G n) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (comparison G n).surjective ⟨_, hx⟩
    exact ⟨y, (algebraComparison G).injective
      ((algebraComparison_apply G n y).trans (congrArg Subtype.val hy))⟩
  · rintro ⟨y, rfl⟩
    exact (algebraComparison_apply G n y).symm ▸ (comparison G n y).property

def pull (φ : L.Hom G) : Total G →ₗ[K] Total L := DirectSum.lmap (restrict φ.first)

theorem algebraComparison_pull (φ : L.Hom G) (x : Total G) :
    algebraComparison L (pull G φ x) = φ.pullExt (algebraComparison G x) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | of n x =>
    exact (congrArg (algebraComparison L) (DirectSum.lmap_lof (restrict φ.first) n x)).trans
      ((algebraComparison_apply L n _).trans
        ((comparison_restrict φ n x).symm.trans
          (congrArg φ.pullExt (algebraComparison_apply G n x)).symm))

end CharTwo.RatCoh.First

#print axioms CharTwo.RatCoh.First.algebraComparison
#print axioms CharTwo.RatCoh.First.summand_mul
#print axioms CharTwo.RatCoh.First.algebraComparison_degree
#print axioms CharTwo.RatCoh.First.algebraComparison_pull
