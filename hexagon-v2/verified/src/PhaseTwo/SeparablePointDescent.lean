import PhaseTwo.SeparablePointNil
import PhaseTwo.SeparablePointChart

/-!
# Descent of an étale point with ground-valued parameters

The two maps into the infinitesimal tensor product with the coordinate
image are lifts of the same point and agree on the parameters. Uniqueness
identifies the maps, then a linear functional extracts the ground values.
-/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
open MvPolynomial Multiplicity Algebra.TensorProduct Bar.FiniteGroup
variable [CharP L 2] [Algebra.FiniteType K A] (h : Pure K L)
include h

theorem descends {x : L ⊗[K] A →ₐ[L] L} {n : ℕ} {v : Fin n → A}
    (hj : JetAt (parameters L v) x) {u : Fin n → K}
    (hu : ∀ i, x (1 ⊗ₜ[K] v i) = algebraMap K L (u i)) (a : A) :
    ∃ k : K, algebraMap K L k = x (1 ⊗ₜ[K] a) := by
  let y := Scalar.restrict L x
  let B := y.range
  let q : A →ₐ[K] B := y.rangeRestrict
  let D := L ⊗[K] B
  let z : D →ₐ[L] L := Scalar.extend L B.val
  let b : L ⊗[K] A →ₐ[L] D := Algebra.TensorProduct.map (AlgHom.id L L) q
  let c := (Algebra.ofId L D).comp x
  let f := parameters (K := K) L v
  have hb (w : A) : b (1 ⊗ₜ[K] w) = 1 ⊗ₜ[K] q w := map_tmul _ _ _ _
  have hc (w : A) : c (1 ⊗ₜ[K] w) = algebraMap L D (y w) := rfl
  have hzb : z.comp b = x := by
    apply Scalar.ext L
    intro w
    rw [AlgHom.comp_apply,hb]
    exact Scalar.extend_one L B.val _
  have hzc : z.comp c = x := AlgHom.ext fun w => z.commutes (x w)
  have he : b.comp f = c.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    have hv : q (v i) = algebraMap K B (u i) := Subtype.ext (hu i)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,
      show f (X i) = 1 ⊗ₜ[K] v i from aeval_X _ _,hb,hc,hv,tensor_ground]
    exact congrArg (algebraMap L D) (hu i).symm
  let : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective q y.rangeRestrict_surjective
  have hz : IsNilpotent (RingHom.ker z) := tensor_ker (B := B) h
  have hh : b = c := (hj D z hz (c.comp f) (by rw [← AlgHom.comp_assoc,hzc])).unique
    ⟨hzb,he⟩ ⟨hzc,rfl⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : B) ≠ 0)
  have hw := DFunLike.congr_fun hh ((1 : L) ⊗ₜ[K] a)
  rw [hb,hc] at hw
  change (1 : L) ⊗ₜ[K] q a = (y a) ⊗ₜ[K] (1 : B) at hw
  have e := congrArg (Bar.FiniteGroup.slice l) hw
  rw [slice_simple,slice_simple,hl,one_smul,Algebra.smul_def,mul_one] at e
  exact ⟨_,e⟩

theorem dense [Infinite K] [IsAlgClosed L] [IsDomain (L ⊗[K] A)]
    (x₀ : L ⊗[K] A →ₐ[L] L) [Module.Finite L (tangentSpace x₀)]
    (hs : Rep.InfSmooth L (L ⊗[K] A)) {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : L ⊗[K] A →ₐ[L] L, x a ≠ 0 ∧ ∀ b : A, ∃ k : K, algebraMap K L k = x (1 ⊗ₜ[K] b) := by
  obtain ⟨x,_,_,_,hx,hj,hu⟩ := chart_point x₀ hs ha
  exact ⟨x,hx,descends h hj hu⟩

end
end PhaseTwo.SeparablePoint
