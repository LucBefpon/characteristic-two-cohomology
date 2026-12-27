import CharTwo.SymbolOpposition
import CharTwo.SymbolOrbitCount

/-!
# From ordinary Peter–Weyl data to the Tate calculation

The only lower bound concerns ordinary functions on G. All the
self-dual matrix coefficients used to test inversion are constructed
by translation of normalized highest sections. Nonvanishing follows
from membership in the open cell, uniformly for every involution in it.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {W : Weights K (G.Point K) Λ} {r : Doubled W}

/-- Ordinary character, section and dimension input. -/
structure Ordinary (B : BigCell W) (o : Opposition r) where
  cover : B.Covers (o.list B)
  lower : B.Lower (o.list B)
  finite : ∀ i, Module.Finite K (G.Induced W i)
  matched : ∀ m i, B.Matched (r.half m i,r.half m i)
  normalized : ∀ m i, NormalSection W (r.half m i)

namespace Ordinary
variable {B : BigCell W} {o : Opposition r} (D : B.Ordinary o)

/-- The two-sided stages here are exactly the height spaces for the
regular action of the product group, restricted to the diagonal. -/
def twoSided : TwoSided r where
  diag := B.diagonal_split
  raises := B.diagonal_raises
  tower := B.tower D.cover
  cell := B.oppositeCell
  normalizes := B.normalizes
  sectionAt := D.normalized
  finite _ _ := D.finite _

theorem top_height (B : BigCell W) (m : ℕ) (i : r.Index m) :
    B.weights.ht (r.half m i,r.half m i) = 2*m := by
  change W.ht (r.half m i) + W.ht (r.half m i) = _
  rw [r.half_height,two_mul]

def fixedTop (m : ℕ) (i : r.Index m) : Frontier.Tate.fixed (B.stages (m+1)).act :=
  ⟨⟨B.top (D.normalized m i),B.top_in_stage (D.matched m i) (top_height B m i) _⟩,
    Subtype.ext (B.selfdual_fixed (B.top_highest (D.matched m i) (D.normalized m i)))⟩

theorem fixedTop_highest (m : ℕ) (i : r.Index m) :
    B.weights.Highest G.biaction (r.half m i,r.half m i) (D.fixedTop m i).val.val :=
  B.top_highest (D.matched m i) (D.normalized m i)

theorem fixedTop_eig (m : ℕ) (i : r.Index m) :
    (D.fixedTop m i).val.val ∈ W.eig G.diagonal (r.wt m i) := by
  intro t ht
  rw [G.diagonal_biaction,r.double _ _ _ ht,sq]
  exact (Weights.mem_eig _ _).mp (D.fixedTop_highest m i).1 (t,t) ⟨ht,ht⟩

theorem fixedTop_nonzero {y : G.Point K} (hy : B.Open y) (m : ℕ) (i : r.Index m) :
    orbitValue y (D.fixedTop m i).val.val ≠ 0 := by
  intro hz
  have h := B.highest_open hy (D.fixedTop_highest m i) (B.top_normal (D.normalized m i))
  exact h ((orbitValue_identity y _).symm.trans ((congrArg G.ε hz).trans (map_zero _)))

theorem fixedTop_pure [∀ j, Module.Finite K (G.Induced W j)] (m : ℕ) (i : r.Index m) :
    (o.project B m (D.fixedTop m i).val).1 i =
      (D.normalized m i).f ⊗ₜ[K] (D.normalized m i).f :=
  B.component_pure _ (top_height B m i) (D.fixedTop m i).val (D.fixedTop_highest m i)
    (B.top_normal _) (D.normalized m i) (D.normalized m i)

theorem fixedTop_off [∀ j, Module.Finite K (G.Induced W j)] (m : ℕ) (i k : r.Index m)
    (hne : k ≠ i) : (o.project B m (D.fixedTop m i).val).1 k = 0 := by
  have hh : (r.half m k,r.half m k) ≠ (r.half m i,r.half m i) :=
    fun he => hne (Sum.inl.inj (o.distinct m (a₁ := .inl k) (a₂ := .inl i) he))
  exact B.component_other _ (top_height B m k) (D.fixedTop m i).val
    (D.fixedTop_highest m i) (top_height B m i) hh

def factors {y : G.Point K} (hy : B.Open y) (m : ℕ) :
    Stage.Factors (B.stages m) (B.stages (m+1)) G.diagonal (orbitValue y).toLinearMap
      (D.twoSided.lines m) (o.Remainder m) := by
  let := D.finite
  refine ⟨o.quotient B D.cover D.lower m, ?_, ?_⟩
  · intro g x z h i
    rw [G.diagonal_biaction] at h
    exact B.component_act _ (top_height B m i) (g,g) x z h
  · intro i
    exact ⟨D.fixedTop m i,D.fixedTop_eig m i,D.fixedTop_nonzero hy m i,
      D.fixedTop_pure m i,D.fixedTop_off m i⟩

theorem at_open {y : G.Point K} (hy : B.Open y) : D.twoSided.At y := by
  intro m
  exact ⟨{ E := o.Remainder m, factors := D.factors hy m }⟩

variable [CharP K 2]

include D in
theorem detect (perfect : ∀ x : K, ∃ z, z^2 = x) {y : G.Point K}
    (hy : B.Open y) (hi : y⁻¹ = y) (a : Frontier.Tate.fixedRing G.σ.toRingHom)
    (ha : orbitValue y a.val = 0) : ∃ x, x + G.σ x = a.val :=
  (D.at_open hy).detect perfect hi a ha

include D in
theorem size (perfect : ∀ x : K, ∃ z, z^2 = x) {y : G.Point K}
    (hy : B.Open y) (hi : y⁻¹ = y) (m : ℕ) :
    Module.Finite K (B.stages m).image ∧
      Module.finrank K (B.stages m).image =
        ∑ n ∈ Finset.range m, ∑ i, Module.finrank K (G.Induced W (r.half n i)) :=
  (D.at_open hy).size perfect hi m

end Ordinary
end
end CharTwo.AffineGroup.BigCell
