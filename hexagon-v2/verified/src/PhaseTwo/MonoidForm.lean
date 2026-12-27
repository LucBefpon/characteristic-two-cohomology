import PhaseTwo.MonoidFormBasis

/-! # Trivializing a form of a monoid algebra with rational monomial lines

No perfectness, roots of coefficients or saturation of the monoid are needed.
-/
namespace PhaseTwo.MonoidForm
noncomputable section
open CharTwo AddMonoidAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {n : ℕ} {M : AddSubmonoid (Lattice n)}
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  {e : R →+* AddMonoidAlgebra L M}
variable (h : Scalar.Extends K L e) (t : M →+ Additive Lˣ)
    (X : Multiplicative M →* R)
    (hx : ∀ m : M, e (X (.ofAdd m)) = single m (t m).toMul.val)

include h hx in
theorem surjective : Function.Surjective (lift K R M X) := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  have hi (z : AddMonoidAlgebra L M) (c : L) :
      ∃ w : AddMonoidAlgebra K M, lift K R M X w = h.part p (c • z) := by
    induction z using AddMonoidAlgebra.induction_on generalizing c with
    | of m =>
      let b := c / (t m).toMul.val
      have hs : c • of L M (.ofAdd m) = b • e (X (.ofAdd m)) := by
        change c • single m (1:L) = _
        rw [hx,smul_single',smul_single',mul_one,div_mul_cancel₀ _ (t m).toMul.ne_zero]
      exact ⟨single m (p b),by rw [hs,h.part_smul,lift_single]⟩
    | add a b ha hb =>
      obtain ⟨u,hu⟩ := ha c
      obtain ⟨v,hv⟩ := hb c
      exact ⟨u+v,by rw [map_add,hu,hv,smul_add,map_add]⟩
    | smul k a ha =>
      rw [smul_smul]
      exact ha _
  intro x
  have hs := hi (e x) 1
  rwa [one_smul,h.part_apply,hp,one_smul] at hs

include h in
theorem split (hl : ∀ m : M, ∃ x : R, ∃ c : L, c ≠ 0 ∧ e x = single m c) :
    ∃ f : R ≃ₐ[K] AddMonoidAlgebra K M, ∀ x : R, ∀ i : M,
      (f x).coeff i = 0 ↔ (e x).coeff i = 0 := by
  obtain ⟨u,hu⟩ := generators h hl
  obtain ⟨Z,hZ⟩ := basis h u hu
  let F := AlgEquiv.ofBijective (lift K R M Z) ⟨injective h u Z hZ,surjective h u Z hZ⟩
  refine ⟨F.symm,fun x i => ?_⟩
  have he := coefficient h u Z hZ (F.symm x) i
  change (e (F (F.symm x))).coeff i = _ at he
  rw [F.apply_symm_apply] at he
  rw [he,mul_eq_zero,or_iff_left (u i).toMul.ne_zero,map_eq_zero_iff _ (algebraMap K L).injective]

end
end PhaseTwo.MonoidForm
