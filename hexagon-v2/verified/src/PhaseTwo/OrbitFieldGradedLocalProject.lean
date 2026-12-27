import PhaseTwo.OrbitFieldGradedLocalSquareLift

/-! # Projection to a homogeneous piece and its doubled degree -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def project (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K A] (m : Ideal A)
    (r : ℕ) : L ⊗[K] Tangent m →ₗ[L] L ⊗[K] Tangent m :=
  (projectionLinear K (adic m) r).baseChange L

theorem project_tmul (r : ℕ) (c : L) (x : Tangent m) :
    project K L m r (c ⊗ₜ[K] x) = c ⊗ₜ[K] proj (adic m) r x :=
  LinearMap.baseChange_tmul (projectionLinear K (adic m) r) c x

theorem project_mem (r : ℕ) (x : L ⊗[K] Tangent m) :
    project K L m r x ∈ part K L m r := by
  rw [part,piece,GaloisProjection.range_base]
  exact ⟨x,rfl⟩

theorem project_of_part {r : ℕ} {x : L ⊗[K] Tangent m} (hx : x ∈ part K L m r) (s : ℕ) :
    project K L m s x = if s = r then x else 0 := by
  rw [part,Submodule.baseChange_eq_span,Submodule.map_coe] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,hb,rfl⟩ := ha
    change project K L m s ((1:L) ⊗ₜ[K] b) = if s = r then (1:L) ⊗ₜ[K] b else 0
    rw [project_tmul,project_of_piece hb]
    split
    · rfl
    rw [TensorProduct.tmul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,ha,hb]; split <;> simp
  | smul c a _ ha => rw [map_smul,ha]; split <;> simp

theorem project_fixed {r : ℕ} {x : L ⊗[K] Tangent m} :
    project K L m r x = x ↔ x ∈ part K L m r :=
  ⟨fun h => h ▸ project_mem r x,fun h => (project_of_part h r).trans (ite_eq_left rfl)⟩

variable [CharP K 2]

theorem projected_square (r : ℕ) (x : L ⊗[K] Tangent m) :
    project K L m (r+r) (x^2) = (project K L m r x)^2 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [AffineGroup.add_sq K (S := L ⊗[K] Tangent m),map_add,hx,hy,map_add,
      AffineGroup.add_sq K (S := L ⊗[K] Tangent m)]
  | tmul c x =>
    nontriviality Tangent m
    let := CharP.of_ringHom_of_ne_zero (algebraMap K (Tangent m)) 2 (by decide)
    rw [Algebra.TensorProduct.tmul_pow,project_tmul,project_square,project_tmul,
      Algebra.TensorProduct.tmul_pow]

theorem part_sq_iff [IsReduced (L ⊗[K] Tangent m)] {r : ℕ} {x : L ⊗[K] Tangent m} :
    x^2 ∈ part K L m (r+r) ↔ x ∈ part K L m r := by
  rw [← project_fixed,← project_fixed,projected_square]
  exact ⟨SquarePair.sq_injective K (R := L ⊗[K] Tangent m),fun h => by rw [h]⟩

end
end PhaseTwo.OrbitFieldGradedLocal
