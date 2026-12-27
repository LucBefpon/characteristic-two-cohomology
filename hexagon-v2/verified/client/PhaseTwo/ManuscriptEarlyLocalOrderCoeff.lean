import PhaseTwo.ManuscriptEarlyLocalComplete
import PhaseTwo.MultiplicityLocalProduct

/-! # The product maximal ideal filtration in terms of coefficients -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}
open MvPolynomial
variable (x : A →ₐ[K] K) {n : ℕ}
local notation "Ix" => Fin n
local notation "Poly" => MvPolynomial Ix A
local notation "Dg" => (Ix →₀ ℕ)
local notation "Xo" => Multiplicity.origin x n

theorem origin_coeff (p : Poly) : (Xo) p = x (p.coeff 0) := by
  change x (aeval (0 : Fin n → A) p) = _
  rw [aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq]

variable {x}

theorem order_coeff {r : ℕ} {p : Poly} (hp : p ∈ (RingHom.ker (Xo))^r) :
    ∀ d : Dg, p.coeff d ∈ (RingHom.ker x)^(r - d.degree) := by
  classical
  induction r generalizing p with
  | zero => intro d; rw [Nat.zero_sub,pow_zero,Ideal.one_eq_top]; trivial
  | succ r ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb d
      rw [MvPolynomial.coeff_mul]
      apply Ideal.sum_mem
      rintro ⟨u,v⟩ huv
      change a.coeff u * b.coeff v ∈ _
      have hd : u.degree + v.degree = d.degree :=
        (map_add Finsupp.degree u v).symm.trans (congrArg Finsupp.degree
          (Finset.mem_antidiagonal.mp huv))
      have hv : b.coeff v ∈ (RingHom.ker x)^(1 - v.degree) := by
        by_cases h : v.degree = 0
        · rw [h,Nat.sub_zero,pow_one,(Finsupp.degree_eq_zero_iff _).mp h,RingHom.mem_ker,
            ← origin_coeff]
          exact hb
        rw [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr h),pow_zero,Ideal.one_eq_top]
        trivial
      have h := Ideal.mul_mem_mul (ih ha u) hv
      rw [← pow_add] at h
      exact Ideal.pow_le_pow_right (show r+1 - d.degree ≤ r - u.degree + (1 - v.degree)
        by omega) h
    intro a b ha hb d
    rw [AddMonoidAlgebra.coeff_add]
    exact Ideal.add_mem _ (ha d) (hb d)

theorem order_monomial (d : Dg) :
    monomial d (1 : A) ∈ (RingHom.ker (Xo))^d.degree := by
  induction d using Finsupp.induction₂ with
  | zero => rw [map_zero,pow_zero,Ideal.one_eq_top]; trivial
  | add_single i k b _ _ ih =>
    rw [map_add,Finsupp.degree_single,pow_add,← one_mul (1 : A),← monomial_mul_monomial,
      ← X_pow_eq_monomial]
    exact Ideal.mul_mem_mul ih (Ideal.pow_mem_pow (RingHom.mem_ker.mpr (origin_X x i)) k)

theorem of_order_coeff {r : ℕ} {p : Poly}
    (hp : ∀ d : Dg, p.coeff d ∈ (RingHom.ker x)^(r - d.degree)) :
    p ∈ (RingHom.ker (Xo))^r := by
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d _
  have hc : (Xo).comp (IsScalarTower.toAlgHom K A (Poly)) = x :=
    AlgHom.ext (origin_C x n)
  have h := Ideal.mul_mem_mul (preserves_power hc _ (hp d)) (order_monomial (x := x) d)
  rw [← pow_add] at h
  change C (p.coeff d) * monomial d (1 : A) ∈ _ at h
  rw [C_mul_monomial,mul_one] at h
  exact Ideal.pow_le_pow_right (show r ≤ r - d.degree + d.degree by omega) h

end Formal

end
end PhaseTwo.Manuscript.Local
