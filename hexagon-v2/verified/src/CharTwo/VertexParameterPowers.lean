import CharTwo.VertexClearCoordinates

/-!
# Parameter powers in a finite extension

Every polynomial normalization of a domain admits a single nonzero
multiplier which kills all the failures of regularity for all powers
of its variables. In a strongly F-regular domain the multiplier can
subsequently be removed by a Frobenius-linear map.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial Regular Stage.Residue

set_option autoImplicit false
variable {σ K S R : Type} [Field K] [CommRing S] [CommRing R]
    {T : Finset σ} {i : σ} {m : ℕ}

theorem variable_powers (hi : i ∉ T) (x : Poly σ K)
    (hx : X i ^ m * x ∈ generated (fun j => X j ^ m) T) :
    x ∈ generated (fun j => X j ^ m) T := by
  classical
  obtain ⟨c,hc⟩ := write_sum hx
  rw [x.as_sum]
  apply Ideal.sum_mem
  intro a ha
  have he : ∃ j ∈ T, m ≤ a j := by
    by_contra! hn
    have hz := congrArg (fun y : Poly σ K => y.coeff (Finsupp.single i m + a)) hc
    rw [coeff_sum,X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hz
    apply mem_support_iff.mp ha
    rw [← hz]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    have hlt : ¬Finsupp.single j m ≤ Finsupp.single i m + a := by
      rw [Finsupp.single_le_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne hji,zero_add]
      exact (hn j hj).not_ge
    rw [X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right hlt]
  obtain ⟨j,hj,hle⟩ := he
  have hfactor : monomial a (x.coeff a) =
      (X j)^m * monomial (a-Finsupp.single j m) (x.coeff a) := by
    rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hle)]
  rw [hfactor]
  exact Ideal.mul_mem_right _ _ (generator_mem (fun j => X j^m) hj)

variable [Algebra S R] {r : σ → S}

theorem coordinate_mem {x : R} (f : R →ₗ[S] S)
    (hx : x ∈ generated (fun j => algebraMap S R (r j)) T) : f x ∈ generated r T := by
  classical
  obtain ⟨a,ha⟩ := write_sum hx
  rw [← ha,map_sum]
  apply Ideal.sum_mem
  intro j hj
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (generator_mem _ hj)

theorem image_mem {x : S} (hx : x ∈ generated r T) (y : R) :
    x • y ∈ generated (fun j => algebraMap S R (r j)) T := by
  classical
  obtain ⟨a,ha⟩ := write_sum hx
  rw [Algebra.smul_def,← ha,map_sum,Finset.sum_mul]
  apply Ideal.sum_mem
  intro j hj
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
    (generator_mem (fun j => algebraMap S R (r j)) hj))

theorem multiplier [IsDomain S] [Module.Finite S R] :
    ∃ c : S, c ≠ 0 ∧ ∀ (r : σ → S) (T : Finset σ) (i : σ),
      (∀ x : S, r i*x ∈ generated r T → x ∈ generated r T) →
      ∀ x : R, algebraMap S R (r i)*x ∈ generated (fun j => algebraMap S R (r j)) T →
        algebraMap S R c * x ∈ generated (fun j => algebraMap S R (r j)) T := by
  obtain ⟨B,hB,v,c,f,hc,hf⟩ := coordinates S R
  refine ⟨c,hc,fun r T i hi x hx => ?_⟩
  rw [← Algebra.smul_def,← hf]
  apply Ideal.sum_mem
  intro b _
  apply image_mem
  apply hi
  let g := (LinearMap.proj b).comp f
  have he := coordinate_mem g hx
  rw [← Algebra.smul_def,map_smul,smul_eq_mul] at he
  exact he

variable [Algebra K R] {H : ℤ → R → Prop} {d : ℕ} {v : σ → R}

theorem powers (h : Free.System K H d v) :
    ∃ c : R, c ≠ 0 ∧ ∀ (m : ℕ) (T : Finset σ) (i : σ), i ∉ T →
      ∀ x : R, v i ^ m * x ∈ generated (fun j => v j ^ m) T →
        c * x ∈ generated (fun j => v j ^ m) T := by
  let e := aeval (R := K) v
  let := e.toRingHom.toAlgebra
  let : Module.Finite (Poly σ K) R := h.finite
  obtain ⟨c,hc,hm⟩ := multiplier (S := Poly σ K) (R := R) (σ := σ)
  refine ⟨e c,fun he => hc (h.injective (he.trans (map_zero _).symm)),?_⟩
  intro m T i hi
  have he : ∀ j, algebraMap (Poly σ K) R (X j ^ m) = v j ^ m := fun j => by
    change aeval v (X j ^ m : Poly σ K) = _
    rw [map_pow,aeval_X]
  simpa only [he, show algebraMap (Poly σ K) R c = e c from rfl] using hm (fun j => X j ^ m) T i (variable_powers hi)

end CharTwo.Vertex.FRegular
