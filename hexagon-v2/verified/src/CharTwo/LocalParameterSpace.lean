import CharTwo.LocalImageDimension
import CharTwo.LocalDegeneration

/-!
# Affine and multiplicative parameter spaces

Localize the polynomial algebra at the product of the multiplicative
coordinates. A prime flag through the all-ones point gives the full
lower bound for its dimension.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra R S]

theorem away_lower (r : R) [IsLocalization.Away r S] (P : Ideal R) [P.IsPrime] (hr : r ∉ P) :
    ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim S := by
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime P) P
  let f := IsLocalization.primeSpectrumOrderIso (Submonoid.powers r) S
  have hs : Submonoid.powers r ≤ P.primeCompl := Submonoid.powers_le.mpr hr
  let g := fun x => f.symm ⟨(e x).val,Set.disjoint_left.mpr (fun _ h h' => hs h
    (show _ ∈ P from (e x).property h'))⟩
  apply Order.krullDim_le_of_strictMono g
  exact fun _ _ h => f.symm.strictMono (e.strictMono h)

theorem away_finite (r : R) [IsLocalization.Away r S] : Algebra.FiniteType R S := by
  let y := IsLocalization.Away.invSelf (S := S) r
  have hy : algebraMap R S r * y = 1 := IsLocalization.Away.mul_invSelf r
  apply Algebra.FiniteType.of_surjective (Polynomial.aeval y)
  intro s
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj r s
  refine ⟨Polynomial.C a * Polynomial.X^n,?_⟩
  rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,← ha,mul_assoc,← mul_pow,hy,
    one_pow,mul_one]

namespace ParameterSpace
open MvPolynomial
variable (K I J : Type) [Field K] [Fintype J]

abbrev Base := MvPolynomial (I ⊕ J) K
def denom : Base K I J := ∏ j : J, X (.inr j)
abbrev Ring := Localization.Away (denom K I J)

theorem denom_one : aeval (fun _ : I ⊕ J => (1 : K)) (denom K I J) = 1 := by
  simp [denom]

theorem denom_ne : denom K I J ≠ 0 := fun he => one_ne_zero
  ((denom_one K I J).symm.trans (by rw [he,map_zero]))

theorem domain : IsDomain (Ring K I J) := Localization.Away.isDomain (denom_ne K I J)

theorem finite [Finite I] : Algebra.FiniteType K (Ring K I J) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (Base K I J))
    (away_finite (denom K I J))

theorem lower [Fintype I] :
    ↑(Fintype.card I + Fintype.card J) ≤ ringKrullDim (Ring K I J) := by
  let f := aeval (R := K) (fun _ : I ⊕ J => (1 : K))
  let M := maximal f
  have hm : denom K I J ∉ M := by
    intro h
    exact one_ne_zero ((denom_one K I J).symm.trans h)
  have hd := poly_point_dim _ M (show RingHom.ker f ≤ M from le_rfl)
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at hd
  exact hd.ge.trans (away_lower _ M hm)

def coord (i : I ⊕ J) : Ring K I J := algebraMap (Base K I J) _ (X i)

variable {K I J}

theorem nonzero (p : Ring K I J →ₐ[K] K) (j : J) : p (coord K I J (.inr j)) ≠ 0 := by
  have hu : IsUnit (algebraMap (Base K I J) (Ring K I J) (denom K I J)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hn : p (algebraMap (Base K I J) (Ring K I J) (∏ i : J, X (.inr i))) ≠ 0 :=
    (hu.map p).ne_zero
  rw [map_prod,map_prod] at hn
  exact fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ j) hz)

theorem ext {p q : Ring K I J →ₐ[K] K}
    (h : ∀ i, p (coord K I J i) = q (coord K I J i)) : p = q :=
  IsLocalization.algHom_ext (Submonoid.powers (denom K I J)) (MvPolynomial.algHom_ext h)

end ParameterSpace
end
end CharTwo.Local
