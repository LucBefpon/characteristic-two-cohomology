import PhaseTwo.DerivedCoverGenerate

/-!
# Finiteness of the covering morphism
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

theorem pow_entry (i : I) (a b : X) :
    D.e i a b ^ D.n =
      D.pull (G.regularL (D.π a)⁻¹ (G.regularR (D.π b) (D.f i))) := by
  apply eval_ext
  intro x
  change D.c i (a*x*b)^D.n =
    G.regular (G.regularL (D.π a)⁻¹ (G.regularR (D.π b) (D.f i))) (D.π x)
  rw [D.power,map_mul,map_mul,G.regular_left,inv_inv,G.regular_right]
  rfl

theorem pow_inv_entry (i : I) (a b : X) :
    D.ei i a b ^ D.n =
      D.pull (G.σ (G.regularL (D.π a)⁻¹ (G.regularR (D.π b) (D.f i)))) := by
  apply eval_ext
  intro x
  let q := G.regularL (D.π a)⁻¹ (G.regularR (D.π b) (D.f i))
  change eval D.ring x⁻¹ (D.e i a b ^ D.n) = (D.π x).eval (G.σ q)
  rw [D.pow_entry,← Point.inv_eval,← map_inv D.π x]
  rfl

theorem sample_power {z : D.ring} (hz : z ∈ D.samples) : ∃ a, z^D.n = D.pull a := by
  rcases hz with ⟨⟨i,s,t⟩,rfl⟩ | ⟨⟨i,s,t⟩,rfl⟩
  · exact ⟨_,D.pow_entry i _ _⟩
  exact ⟨_,D.pow_inv_entry i _ _⟩

open Polynomial in
theorem finite [Finite I] : D.morph.pull.toRingHom.Finite := by
  let := D.pull.toAlgebra
  let : IsScalarTower K A D.ring := IsScalarTower.of_algebraMap_eq fun k => (D.pull.commutes k).symm
  have hi : ∀ z ∈ D.samples, IsIntegral A z := by
    intro z hz
    obtain ⟨a,ha⟩ := D.sample_power hz
    refine ⟨Polynomial.X^D.n - C a,monic_X_pow_sub_C a D.pos.ne',?_⟩
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,ha]
    exact sub_self _
  let M := Algebra.adjoin A D.samples
  let := Algebra.finite_adjoin_of_finite_of_isIntegral D.samples_finite hi
  have ht : ∀ z : D.ring, z ∈ M :=
    D.samples_generate (M.restrictScalars K) (fun a => M.algebraMap_mem a) Algebra.subset_adjoin
  exact Module.Finite.of_surjective M.val.toLinearMap fun z => ⟨⟨z,ht z⟩,rfl⟩

theorem finiteType [Finite I] [Algebra.FiniteType K A] : Algebra.FiniteType K D.ring := by
  let := D.pull.toAlgebra
  let : IsScalarTower K A D.ring := IsScalarTower.of_algebraMap_eq fun k => (D.pull.commutes k).symm
  let : Module.Finite A D.ring := D.finite
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
    (inferInstance : Algebra.FiniteType A D.ring)

end Realization
end
end PhaseTwo.DerivedCover

