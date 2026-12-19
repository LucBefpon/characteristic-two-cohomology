import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.FinitePresentation

/-!
# Principal charts for a morphism of affine schemes

FreeOn allows arbitrary free rank. A nonzero denominator in an injective
map of domains ensures that the rank is nonzero. The principal chart maps
are finitely presented whenever both rings are of finite type over K.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

abbrev away (i : B →ₐ[K] A) (s : B) : Localization.Away s →+* Localization.Away (i s) :=
  Localization.awayMap i.toRingHom s

theorem away_apply (i : B →ₐ[K] A) (s x : B) :
    away i s (algebraMap B (Localization.Away s) x) =
      algebraMap A (Localization.Away (i s)) (i x) := by
  unfold away Localization.awayMap IsLocalization.Away.map
  rw [IsLocalization.map_eq]
  rfl

def FreeOn (i : B →ₐ[K] A) (s : B) : Prop :=
  letI := (away i s).toAlgebra
  Module.Free (Localization.Away s) (Localization.Away (i s))

def Covers (i : B →ₐ[K] A) (U : Set B) : Prop := Ideal.span (i '' U) = ⊤

omit [Algebra K A] in
theorem away_finiteType (x : A) : Algebra.FiniteType A (Localization.Away x) := by
  let S := Localization.Away x
  let w : S := IsLocalization.Away.invSelf x
  apply Algebra.FiniteType.of_surjective (Polynomial.aeval (R := A) w)
  intro y
  obtain ⟨m,z,h⟩ := IsLocalization.Away.surj x y
  refine ⟨Polynomial.C z * Polynomial.X^m,?_⟩
  rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,←h,mul_assoc,←mul_pow,
    show algebraMap A S x * w = 1 from IsLocalization.Away.mul_invSelf x,one_pow,mul_one]

theorem finiteType [Algebra.FiniteType K A] (i : B →ₐ[K] A) : i.toRingHom.FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K B)
  rw [show i.toRingHom.comp (algebraMap K B) = algebraMap K A from RingHom.ext i.commutes,
    RingHom.finiteType_algebraMap]
  infer_instance

theorem away_finite [Algebra.FiniteType K A] (i : B →ₐ[K] A) (s : B) :
    (away i s).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap B (Localization.Away s))
  rw [show (away i s).comp _ =
      (algebraMap A (Localization.Away (i s))).comp i.toRingHom from RingHom.ext (away_apply i s)]
  exact (RingHom.finiteType_algebraMap.mpr (away_finiteType (i s))).comp (finiteType i)

theorem away_presented [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (i : B →ₐ[K] A) (s : B) : (away i s).FinitePresentation := by
  let := Algebra.FiniteType.isNoetherianRing K B
  let := away_finiteType s
  let := Algebra.FiniteType.isNoetherianRing B (Localization.Away s)
  exact RingHom.FinitePresentation.of_finiteType.mp (away_finite i s)

end
end CharTwo.OrbitOpen
