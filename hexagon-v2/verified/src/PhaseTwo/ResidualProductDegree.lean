import PhaseTwo.ResidualProductDegreeSubset

/-!
# Fraction field degree on the localized invariant product
-/
namespace PhaseTwo.Residual.OpenProduct
noncomputable section
open CharTwo MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K ι : Type} [Field K] {C D : Type} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D]

variable [IsDomain C] [IsDomain D]

theorem embed_degree (K ι : Type) [Field K] (p q : ℕ) (C : Type) [CommRing C] [Algebra K C]
    [IsDomain C] [IsDomain (OpenProduct ι p q C)] :
    Degree.degree (embed K ι p q C).toRingHom embed_inj = 1 :=
  OrbitOpen.localization_degree _ (divisor_ne ι p q C)

variable [CharP K 2]

theorem invariantMap_degree (ι : Type) [Fintype ι] (p q : ℕ) {e : D →ₐ[K] C}
    (he : Function.Injective e) :
    letI := domain ι p q D
    letI := domain ι p q C
    Degree.degree (invariantMap ι p q e).toRingHom (invariantMap_inj ι p q he) =
      2^(Fintype.card ι + p) * Degree.degree e.toRingHom he := by
  classical
  let := domain ι p q D
  let := domain ι p q C
  let t : Finset (ι ⊕ Fin p ⊕ Fin q) := Finset.univ.disjSum (Finset.univ.disjSum ∅)
  have ht : t.card = Fintype.card ι + p := by
    simp only [t,Finset.card_disjSum,Finset.card_univ,Finset.card_empty,add_zero,Fintype.card_fin]
  have heq : variablePower e (firstPower (ι := ι) (p := p) (q := q)) = selective e t := by
    apply congrArg (variablePower e)
    funext i
    rcases i with i | (i|i) <;> simp [firstPower,t]
  have h := first_embedding ι p q e
  rw [heq] at h
  have h₁ := Degree.degree_comp (embed K ι p q D).toRingHom embed_inj
    (invariantMap ι p q e).toRingHom (invariantMap_inj ι p q he)
  have h₂ := Degree.degree_comp (selective e t).toRingHom (selective_inj he t)
    (embed K ι p q C).toRingHom embed_inj
  rw [embed_degree,one_mul] at h₁
  rw [embed_degree,mul_one,selective_degree he,ht] at h₂
  have hc := Degree.degree_congr
    ((invariantMap ι p q e).toRingHom.comp (embed K ι p q D).toRingHom)
    ((invariantMap_inj ι p q he).comp embed_inj)
    (j := (embed K ι p q C).toRingHom.comp (selective e t).toRingHom)
    ((embed_inj (K := K) (ι := ι) (p := p) (q := q) (C := C)).comp (selective_inj he t))
    (fun x => DFunLike.congr_fun h x)
  exact h₁.trans (hc.trans h₂.symm)

end
end PhaseTwo.Residual.OpenProduct

