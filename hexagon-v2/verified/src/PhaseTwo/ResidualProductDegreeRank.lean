import PhaseTwo.ResidualProductPowers
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Algebraic.Integral
import CharTwo.VertexOrbitOpenLocalDegree

/-!
# Degree calculations over polynomial rings

Field degree is invariant under adjoining independent variables. The
single-variable squaring step has an explicit free basis consisting of
one and the variable.
-/
namespace PhaseTwo.Residual.OpenProduct
noncomputable section
open CharTwo MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K ι : Type} [Field K] {C D : Type} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D]

section

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]

omit [IsDomain S] in
theorem rank_two (f : R →+* S) (y : S)
    (h : Function.Bijective (fun p : R × R => f p.1 + f p.2 * y)) : Degree.rank f = 2 := by
  let := f.toAlgebra
  let l : (R × R) →ₗ[R] S :=
    { toFun p := f p.1 + f p.2 * y
      map_add' := by
        intro p q
        simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]
        abel
      map_smul' := by
        intro c p
        change f (c*p.1) + f (c*p.2) * y = _
        rw [RingHom.id_apply,Algebra.smul_def,map_mul,map_mul]
        change _ = f c * _
        ring }
  let e : (R × R) ≃ₗ[R] S := LinearEquiv.ofBijective l h
  change Module.finrank R S = 2
  rw [← e.finrank_eq,Module.finrank_prod,Module.finrank_self]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem degree_map (ι : Type) (f : R →+* S) (hf : Function.Injective f) :
    Degree.degree (MvPolynomial.map (σ := ι) f) (MvPolynomial.map_injective f hf) =
      Degree.degree f hf := by
  rw [Degree.degree_eq_rank,Degree.degree_eq_rank]
  let := f.toAlgebra
  change Module.finrank (MvPolynomial ι R) (MvPolynomial ι S) = Module.finrank R S
  rw [Module.finrank,Module.finrank,rank_mvPolynomial_mvPolynomial,Cardinal.lift_id]

end

end
end PhaseTwo.Residual.OpenProduct

