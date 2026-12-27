import CharTwo.ScalarQuotient
import CharTwo.ScalarDensity

/-!
# Reduced scalar extensions before geometric reducedness

Contraction of the radical provides an injection even if scalar
extension does not yet commute with reduction. This supplies dense
families of points on the original algebra to which the local
factorization test applies.
-/
namespace CharTwo.Scalar.Extends
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    {i : A →+* B} (h : Extends K L i)
    {I : Ideal A} {J : Ideal B} (he : I.map i = J)

include h in
theorem reduction_injective : Function.Injective (Scalar.reduction i he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Scalar.reduction_apply,Ideal.Quotient.eq_zero_iff_mem] at hx
  obtain ⟨n,hn⟩ := hx
  rw [← he,← map_pow] at hn
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨n,h.map_mem_iff.mp hn⟩

include h in
theorem reduction_scalar (c : K) :
    Scalar.reduction i he (algebraMap K (A ⧸ I.radical) c) =
      algebraMap L (B ⧸ J.radical) (algebraMap K L c) := by
  change Ideal.Quotient.mk J.radical (i (algebraMap K A c)) = _
  rw [h.scalar]
  rfl

variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

def reductionPoint (p : (B ⧸ J.radical) →ₐ[L] R) : (A ⧸ I.radical) →ₐ[K] R where
  __ := p.toRingHom.comp (Scalar.reduction i he)
  commutes' c := by
    change p (Scalar.reduction i he (algebraMap K (A ⧸ I.radical) c)) = _
    rw [h.reduction_scalar he,p.commutes,← IsScalarTower.algebraMap_apply]

theorem reductionPoint_apply (p : (B ⧸ J.radical) →ₐ[L] R) (x : A ⧸ I.radical) :
    h.reductionPoint he p x = p (Scalar.reduction i he x) := rfl

theorem reduction_dense {ι : Type*} (p : ι → (B ⧸ J.radical) →ₐ[L] L)
    (hd : ∀ x, (∀ j, p j x = 0) → x = 0) :
    ∀ x, (∀ j, h.reductionPoint he (p j) x = 0) → x = 0 :=
  fun _ hx => h.reduction_injective he ((hd _ hx).trans (map_zero _).symm)

omit [IsScalarTower K L R] in
theorem reduction_factors {S : Type} [CommRing S] [Algebra L S] [IsReduced S]
    (p : (B ⧸ J.radical) →ₐ[L] L) (g : L →ₐ[K] R)
    (q : (B ⧸ J.radical) →ₐ[L] S) (u : S →ₐ[L] R)
    (hp : ∀ a, u (q (Ideal.Quotient.mk J.radical (i a))) =
      g (p (Ideal.Quotient.mk J.radical (i a)))) :
    Factors g (h.reductionPoint he p) := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    h.reductionPoint he q,u,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hp a

end
end CharTwo.Scalar.Extends
