import PhaseTwo.ManuscriptPicardPairDual

/-!
# Recovering the two modules from an equivariant factorization
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {R L A M : Type} [CommRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    [CommRing A] [CommGroup M] {f : R →+* A} {I J : Submodule R L}
    {E : Grading f M} {c : M} {h : I*J = 1}

structure Factors (E : Grading f M) (c : M) (h : I*J = 1) where
  u : I → A
  v : J → A
  hu : ∀ i, E.eig c (u i)
  hv : ∀ j, E.eig c⁻¹ (v j)
  eq : ∀ i j, f (pair h i j) = u i * v j

theorem extract_factors (h : I * J = 1) (hr : E.Realizes I J c) : Nonempty (Factors E c h) := by
  obtain ⟨u,v,hu,hv,he⟩ := hr
  refine ⟨u,v,hu,hv,fun i j => ?_⟩
  obtain ⟨b,hb,hf⟩ := he i j
  have he' := IsFractionRing.injective R L ((pair_map h i j).trans hb.symm)
  rw [he',hf]

namespace Factors

variable (q : Factors E c h)

def opposite (q : Factors E c h) : Factors E c⁻¹ ((mul_comm J I).trans h) where
  u := q.v
  v := q.u
  hu := q.hv
  hv := by rw [inv_inv]; exact q.hu
  eq j i := by
    rw [mul_comm (q.v j),← q.eq]
    congr 1
    apply IsFractionRing.injective R L
    rw [pair_map,pair_map,mul_comm]

variable [IsDomain A]

theorem some_pair (q : Factors E c h) : ∃ i j, q.u i ≠ 0 ∧ q.v j ≠ 0 := by
  obtain ⟨i,j,he⟩ := pair_nonzero h f
  rw [q.eq] at he
  exact ⟨i,j,left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem add (i j : I) : q.u (i+j) = q.u i + q.u j := by
  obtain ⟨_,t,_,ht⟩ := q.some_pair
  apply mul_right_cancel₀ ht
  rw [add_mul,← q.eq,← q.eq,← q.eq,← map_add]
  congr 1
  apply IsFractionRing.injective R L
  rw [map_add,pair_map,pair_map,pair_map,Submodule.coe_add,add_mul]

theorem smul (r : R) (i : I) : q.u (r • i) = f r * q.u i := by
  obtain ⟨_,t,_,ht⟩ := q.some_pair
  apply mul_right_cancel₀ ht
  rw [mul_assoc,← q.eq,← q.eq,pair_smul,map_mul]

omit [IsDomain A] in
theorem inj : Function.Injective q.u := by
  obtain ⟨i,j,he⟩ := pair_nonzero h (algebraMap R L)
  rw [pair_map] at he
  intro a b hab
  apply Subtype.ext
  apply mul_right_cancel₀ (right_ne_zero_of_mul he)
  rw [← pair_map h,← pair_map h]
  congr 1
  apply E.injective
  rw [q.eq,q.eq,hab]

theorem lift {a : A} (ha : ∀ i, ∃ r, f r = q.u i * a) : ∃ j, q.v j = a := by
  choose b hb using ha
  let v : Module.Dual R I :=
    { toFun := b
      map_add' := fun i j => E.injective (by rw [map_add,hb,hb,hb,q.add,add_mul])
      map_smul' := fun r i => E.injective (by
        rw [RingHom.id_apply,smul_eq_mul,map_mul,hb,hb,q.smul,mul_assoc]) }
  obtain ⟨j,hj⟩ := pairing_surj h v
  obtain ⟨i,_,hi,_⟩ := q.some_pair
  refine ⟨j,mul_left_cancel₀ hi ?_⟩
  rw [← q.eq,hj]
  exact hb i

end Factors
end PhaseTwo.ManuscriptPicard
