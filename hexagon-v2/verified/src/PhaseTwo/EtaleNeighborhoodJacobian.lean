import PhaseTwo.EtaleNeighborhoodComponent

/-! # Global Jacobian presentation of a pointed étale algebra in characteristic two -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale
open MvPolynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}


universe u

/-- The Jacobian of these equations is the identity. The exact first-variation
formula holds on arbitrary tests, even if products of distinct increments
need not vanish. -/
theorem first_variation [CharP R 2] (Q : Fin n → MvPolynomial (Fin n) R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x v : Fin n → T) (hv : ∀ i, v i ^ 2 = 0) (i : Fin n) :
    aeval (x + v) (equation Q i) - aeval x (equation Q i) = v i := by
  have htwo : (2 : T) = 0 := by
    have hr : (2 : R) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R 2
    rw [← map_ofNat (algebraMap R T) 2,hr,map_zero]
  have he : (aeval (R := R) (x + v)).comp (evenSub R n) = (aeval x).comp (evenSub R n) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,AlgHom.comp_apply,show evenSub R n (X j) = X j ^ 2 from aeval_X _ _,
      map_pow,map_pow,aeval_X,aeval_X,Pi.add_apply,_root_.add_sq,hv,htwo,zero_mul,zero_mul,
      add_zero,add_zero]
  have he' : aeval (x + v) (evenSub R n (Q i)) = aeval x (evenSub R n (Q i)) :=
    DFunLike.congr_fun he _
  rw [equation,map_sub,map_sub,aeval_X,aeval_X,he',Pi.add_apply]
  abel

/-- A principal open and closed subscheme of a scheme with as many
equations as variables and identity Jacobian. -/
def Jacobian (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ (n : ℕ) (Q : Fin n → MvPolynomial (Fin n) R) (t : equations Q),
    IsIdempotentElem t ∧ Nonempty (Localization.Away t ≃ₐ[R] S)

omit [Algebra R S] in
theorem jacobian {K : Type} [Field K] [Algebra K R] [Algebra K S] [IsAlgClosed K]
    [CharP K 2] [Algebra.FiniteType K R] [Algebra.FiniteType K S] [Nontrivial S]
    {f : R →ₐ[K] S} (h : Certificate f) :
    letI := f.toRingHom.toAlgebra; Jacobian R S := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let := f.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  let := Algebra.FiniteType.isNoetherianRing K R
  have h' : Certificate (IsScalarTower.toAlgHom K R S) := h
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K R S)
  choose Q hQ using fun i => even_surjective h' p hp (p (X i))
  refine ⟨n,Q,cut_out (splits_of_lifts h) p hp ?_⟩
  intro i
  rw [equation,map_sub]
  exact sub_eq_zero.mpr (hQ i).symm


end
end PhaseTwo.EtaleNeighborhood
