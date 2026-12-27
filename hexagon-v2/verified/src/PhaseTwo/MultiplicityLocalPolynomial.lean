import PhaseTwo.MultiplicityLocalVariable

/-!
# The tangent cone of a product with the affine line

The isomorphism is obtained first on the full scheme tangent rings,
then on their reductions. This also applies in the presence of
embedded components.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]
open Polynomial
variable {x : R →ₐ[K] K}

theorem lineMap_term (x : R →ₐ[K] K) {n : ℕ} {p : R[X]}
    (h : p ∈ adic (RingHom.ker (line x)) n) :
    ∃ z, lineMap x z = term (adic (RingHom.ker (line x))) n p h := by
  let m := RingHom.ker x
  induction n generalizing p with
  | zero =>
    have hc : p.coeff 0 ∈ adic m 0 := Symbol.mem_zero _ _
    refine ⟨C (term (adic m) 0 _ hc),?_⟩
    rw [lineMap_C,embedConstant,gradedArrow_term,term_eq_iff]
    rw [adic,pow_one,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact line_C x _
  | succ n ih =>
    have hc := line_order_const h
    have hd := line_order_div h
    obtain ⟨z,hz⟩ := ih hd
    refine ⟨z * X + C (term (adic m) (n+1) _ hc),?_⟩
    rw [map_add,map_mul,lineMap_X,lineMap_C,hz,lineSymbol,term_mul,embedConstant,
      gradedArrow_term,term_add]
    exact term_congr _ (divX_mul_X_add p)

theorem lineMap_surjective (x : R →ₐ[K] K) : Function.Surjective (lineMap x) := by
  intro z
  induction z using gr_induction _ with
  | zero => exact ⟨_,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨_,map_add _ u v⟩
  | hom i a h => exact lineMap_term x h

def line_graded (x : R →ₐ[K] K) :
    Tangent (RingHom.ker (line x)) ≃ₐ[K] Polynomial (Tangent (RingHom.ker x)) :=
  (AlgEquiv.ofBijective (lineMap x) ⟨lineMap_injective x,lineMap_surjective x⟩).symm

def polynomial_reduction (K : Type) [Field K] [Algebra K R] :
    Reduced (R[X]) ≃ₐ[K] Polynomial (Reduced R) := by
  let f := Ideal.Quotient.mkₐ K (nilradical R)
  let g := Polynomial.mapAlgHom f
  have hs : Function.Surjective g :=
    Polynomial.map_surjective f.toRingHom (Ideal.Quotient.mkₐ_surjective K _)
  have hk : nilradical (R[X]) = RingHom.ker g := by
    ext p
    rw [mem_nilradical,Polynomial.isNilpotent_iff,RingHom.mem_ker]
    change (∀ i, IsNilpotent (p.coeff i)) ↔ Polynomial.map f.toRingHom p = 0
    constructor
    · intro h
      ext i
      rw [coeff_map,coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (h i))
    intro h i
    have he := congrArg (fun p : Polynomial (Reduced R) => p.coeff i) h
    simp only [coeff_map,coeff_zero] at he
    exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  exact (Ideal.quotientEquivAlgOfEq K hk).trans (Ideal.quotientKerAlgEquivOfSurjective hs)

def line_reduced (x : R →ₐ[K] K) :
    reducedAt (line x) ≃ₐ[K] Polynomial (reducedAt x) :=
  (reductionCongr (line_graded x)).trans (polynomial_reduction K)

theorem EqualAt.line [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    {y : B →ₐ[K] K} (h : EqualAt x y) : EqualAt (line x) (line y) := by
  obtain ⟨e⟩ := h.cone
  exact ⟨⟨((line_reduced x).trans (Polynomial.mapAlgEquiv e)).trans (line_reduced y).symm⟩,
    by rw [line_dimension,line_dimension,h.dimension],
    by rw [line_multiplicity,line_multiplicity,h.samuel]⟩

end
end PhaseTwo.Multiplicity
