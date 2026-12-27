import PhaseTwo.ManuscriptNormalAverage

/-!
# Descent of normality by contraction of principal ideals

Only the equality of principal ideal contractions is needed here.
The lift used in the geometric argument need not be a ring retraction.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

theorem normal_dvd [IsDomain A] [IsDomain B] [IsIntegrallyClosed B]
    (i : A →+* B) (hi : Function.Injective i)
    (h : ∀ d x, i d ∣ i x → d ∣ x) : IsIntegrallyClosed A := by
  let := i.toAlgebra
  let E := FractionRing B
  let L := FractionRing A
  have he : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A B E]
    exact (IsFractionRing.injective B E).comp hi
  let j : L →ₐ[A] E := IsFractionRing.liftAlgHom
    (show Function.Injective (Algebra.ofId A E) from he)
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map j).tower_top (A := B))
  obtain ⟨a,d,hd,ha⟩ := IsFractionRing.div_surjective A x
  have hd' : algebraMap A L d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero hd)
  have hh := congrArg j ((div_eq_iff hd').mp ha)
  rw [map_mul,← hy,j.commutes,j.commutes,IsScalarTower.algebraMap_apply A B E,
    IsScalarTower.algebraMap_apply A B E,mul_comm,← map_mul] at hh
  obtain ⟨b,hb⟩ := h d a ⟨y,IsFractionRing.injective B E hh⟩
  refine ⟨b,?_⟩
  apply mul_right_cancel₀ hd'
  rw [← (div_eq_iff hd').mp ha,hb,map_mul,mul_comm]

end
end PhaseTwo.ManuscriptNormal
