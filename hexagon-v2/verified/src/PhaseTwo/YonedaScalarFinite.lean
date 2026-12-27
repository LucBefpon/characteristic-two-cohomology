import PhaseTwo.YonedaScalarCocycle
import PhaseTwo.YonedaScalarTrivial

/-! # Existence of base change, including finite rational Yoneda diagrams -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {n : ℕ}
variable (L)

omit [Algebra.FiniteType K A] in
theorem triv_extended : Extended K L F (triv G) :=
  ground_extended (triv G) fun _ => rfl

theorem exists_baseChange (x : Extension ε n) :
    ∃ y : Extension θ n, BaseChange G x y := by
  have h (a : G.Dist) : G.extendDist L ((1 : L) ⊗ₜ[K] a) = F a := by
    rw [G.extendDist_tmul,one_smul]
  obtain ⟨y,hy⟩ := diagram_exists (G.extendDist L) h (triv_extended G L) x
  exact ⟨y,(diagram_iff G).mpr hy⟩

theorem finite_baseChange {x : Extension ε n} {y : Extension θ n}
    (c : BaseChange G x y) (h : x.FiniteTerms) : y.FiniteTerms :=
  diagram_finite ((diagram_iff G).mp c) h

theorem exists_finite (x : G.FiniteSequence n) :
    ∃ y : (G.extendField L).FiniteSequence n, BaseChange G x.toAll y.toAll := by
  obtain ⟨y,hy⟩ := exists_baseChange G L x.toAll
  have h : y.FiniteTerms := finite_baseChange G L hy x.toFinite.terms
  obtain ⟨z,hz⟩ := Rational.Extension.toFinite_surjective
    (G := (G.extendField L).firstGroup) (n := n) ⟨y,h⟩
  refine ⟨z,?_⟩
  change BaseChange G x.toAll z.toFinite.val
  rw [hz]
  exact hy

end
end PhaseTwo.YonedaScalar
