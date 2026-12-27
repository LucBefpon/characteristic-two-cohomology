import PhaseTwo.KernelFieldLine

/-! # Every nonzero canonical line is a closed immersion over its own field -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polynomial_descend {L : Type} [Field L] [Algebra K L]
    (p : A →ₐ[K] K[X]) (q : L ⊗[K] A →ₐ[L] L[X])
    (hq : ∀ a, (p a).map (algebraMap K L) = q (1 ⊗ₜ[K] a))
    (ho : Function.Surjective q) : Function.Surjective p := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have he (z : L ⊗[K] A) (n : ℕ) : (p (slice u z)).coeff n = u ((q z).coeff n) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add,map_add,map_add,coeff_add,coeff_add,map_add,hz,hw]
    | tmul c a =>
      rw [slice_tmul,map_smul,AddMonoidAlgebra.coeff_smul_apply,Scalar.map_tmul,← hq,AddMonoidAlgebra.coeff_smul_apply,coeff_map,
        smul_eq_mul,smul_eq_mul,mul_comm c,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  intro f
  obtain ⟨z,hz⟩ := ho (f.map (algebraMap K L))
  refine ⟨slice u z,?_⟩
  ext n
  rw [he,hz,coeff_map,Algebra.algebraMap_eq_smul_one,map_smul,hu,smul_eq_mul,mul_one]

include hφ in
theorem line_closed (hx : x.val ≠ 0) : φ.ClosedImmersion := by
  let L := AlgebraicClosure K
  have hn : (extendNull red L x).val ≠ 0 := by
    rw [vector_null]
    intro hz
    apply hx
    apply vector_injective L
    rw [hz,vector,TensorProduct.tmul_zero,map_zero]
  have hc : Canonical (red.extendField L) (extendNull red L x)
      (DLine.curve (red.extendField L) (extendNull red L x)) :=
    (canonical_closed_iff _ _ _).mpr (DLine.at_scalar _ _)
  exact polynomial_descend φ.pull _ (compare_pull red x L hc hφ) (DLine.closed _ _ hn)

end
end PhaseTwo.KernelField
