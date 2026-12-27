import CharTwo.FiberDescent

/-!
# Descent across an inseparable parametrization of a projective orbit

This is the arbitrary-characteristic form of the fibre argument of
`CharTwo.Fiber`, using its ideal of differences and the same field equalizer.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Fiber Algebra.TensorProduct
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] [IsAlgClosed K] [Algebra.FiniteType K A]
    (f : B →ₐ[K] A) (a : A)
include ℓ

theorem power [Nontrivial A] (hc : Constant f a) :
    ∃ n : ℕ, ∀ {C : Type} [CommRing C] [Algebra K C] (p q : A →ₐ[K] C),
      p.comp f = q.comp f → p (a^(ℓ^n : ℕ)) = q (a^(ℓ^n : ℕ)) := by
  let : Nontrivial (A ⊗[K] A) :=
    (productMap (AlgHom.id K A) (AlgHom.id K A)).toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (A ⊗[K] A)) ℓ (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨n,hn⟩ := difference f a hc
  have h : (includeLeft (S := K) a - includeRight a) ^ (ℓ^n : ℕ) ∈ relation f := by
    have he : ℓ^n = ℓ^n - n + n := (Nat.sub_add_cancel (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le n))).symm
    rw [he,pow_add]
    exact (relation f).mul_mem_left _ hn
  rw [sub_pow_char_pow] at h
  refine ⟨n,fun {C} _ _ p q he => ?_⟩
  have le : relation f ≤ RingHom.ker (productMap p q) := by
    apply (relation_le _ _).mpr
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, AffineGroup.product_left, AffineGroup.product_right]
    exact DFunLike.congr_fun he b
  have eq : productMap p q ((includeLeft (S := K) a)^(ℓ^n : ℕ) - (includeRight a)^(ℓ^n : ℕ)) = 0 := le h
  rw [map_sub,map_pow,map_pow,AffineGroup.product_left,AffineGroup.product_right] at eq
  rw [map_pow,map_pow]
  exact sub_eq_zero.mp eq

theorem descend [IsDomain A] (hf : Function.Injective f) (hc : Constant f a) :
    ∃ (n : ℕ) (x y : B), y ≠ 0 ∧ f x = a^(ℓ^n : ℕ) * f y := by
  let := Function.Injective.isDomain f hf
  let F := FractionRing B
  let L := FractionRing A
  let g := (algebraMap A L).comp f.toRingHom
  have hg : Function.Injective g := (IsFractionRing.injective A _).comp hf
  let j : F →+* L := IsFractionRing.lift hg
  let := j.toAlgebra
  have extend (b : B) :
      algebraMap F L (algebraMap B F b) = algebraMap A L (f b) :=
    IsFractionRing.lift_algebraMap hg b
  have tower : IsScalarTower K F L := by
    apply IsScalarTower.of_algebraMap_eq
    intro k
    rw [IsScalarTower.algebraMap_apply K B F, extend, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K A L]
  let l : L →ₐ[F] L ⊗[F] L := includeLeft
  let r : L →ₐ[F] L ⊗[F] L := includeRight
  let t := IsScalarTower.toAlgHom K A L
  let p := (l.restrictScalars K).comp t
  let q := (r.restrictScalars K).comp t
  have he : p.comp f = q.comp f := by
    apply AlgHom.ext
    intro b
    change l (algebraMap A L (f b)) = r (algebraMap A L (f b))
    rw [← extend, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨n,hn⟩ := power ℓ f a hc
  have hc' := hn p q he
  obtain ⟨z,hz⟩ := tensor_equalizer (F := F) (L := L)
    (x := algebraMap A L (a^(ℓ^n : ℕ))) hc'
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective B z
  refine ⟨n,x,y,nonZeroDivisors.ne_zero hy,IsFractionRing.injective A L ?_⟩
  have hne : algebraMap B F y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr (nonZeroDivisors.ne_zero hy)
  have hh := congrArg (algebraMap F L) ((div_eq_iff hne).mp hxy)
  rw [map_mul, extend, extend, hz] at hh
  exact hh.trans (map_mul _ _ _).symm

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
