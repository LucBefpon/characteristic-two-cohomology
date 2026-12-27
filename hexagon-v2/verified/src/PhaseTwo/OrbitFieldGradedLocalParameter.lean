import PhaseTwo.OrbitFieldGradedLocalRegularJet
import PhaseTwo.MultiplicityLocalProduct
import PhaseTwo.RepReg

/-! # Étale parameters with prescribed linear terms over any field -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open AffineGroup.OrbitRank Module MvPolynomial Rep
variable {d : ℕ}

abbrev zeroPoint (K : Type) [Field K] (d : ℕ) := origin (AlgHom.id K K) d

theorem zero_rank (K : Type) [Field K] (d : ℕ) :
    finrank K (piece K (RingHom.ker (zeroPoint K d)) 1) = d := by
  let : Subsingleton (tangentSpace (AlgHom.id K K)) := by
    constructor
    intro v w
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    exact (tangent_scalar v c).trans (tangent_scalar w c).symm
  rw [Cone.first_rank,zeroPoint,affine_dimension,finrank_zero_of_subsingleton,zero_add]

def variableClass (K : Type) [Field K] (i : Fin d) :
    piece K (RingHom.ker (zeroPoint K d)) 1 :=
  let h : X i ∈ adic (RingHom.ker (zeroPoint K d)) 1 := by
    rw [adic,pow_one]
    exact origin_X _ i
  ⟨term _ 1 _ h,mem_piece.mpr ⟨_,_,rfl⟩⟩

variable (p : B →ₐ[K] K) (b : Basis (Fin d) K (piece K (RingHom.ker p) 1))

theorem parameters :
    ∃ f : MvPolynomial (Fin d) K →ₐ[K] B, ∃ h : p.comp f = zeroPoint K d,
      ∀ i : Fin d, firstArrow h (variableClass K i) = b i := by
  choose a ha he using fun i => mem_piece.mp (b i).property
  let f : MvPolynomial (Fin d) K →ₐ[K] B := aeval a
  have h : p.comp f = zeroPoint K d := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show f (X i) = a i from aeval_X _ _,zeroPoint,origin_X]
    have hc := ha i
    rw [adic,pow_one] at hc
    exact hc
  refine ⟨f,h,fun i => Subtype.ext ?_⟩
  rw [variableClass,firstArrow_term,← he,term_eq_iff,show f (X i) = a i from aeval_X _ _,sub_self]
  exact Ideal.zero_mem _

theorem regular_parameters [Algebra.FiniteType K B] (hp : Regular p) :
    ∃ f : MvPolynomial (Fin d) K →ₐ[K] B, ∃ h : p.comp f = zeroPoint K d,
      JetAt f p ∧ ∀ i : Fin d, firstArrow h (variableClass K i) = b i := by
  obtain ⟨f,h,he⟩ := parameters p b
  let := (point_rational p).finite_piece 1
  let := (point_rational (zeroPoint K d)).finite_piece 1
  have hd := (zero_rank K d).trans ((finrank_eq_card_basis b).trans (Fintype.card_fin d)).symm
  have hs : Function.Surjective (firstArrow h) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨variableClass K i,he i⟩
  exact ⟨f,h,jet_of_regular h hp ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩,he⟩

end
end PhaseTwo.OrbitFieldGradedLocal
