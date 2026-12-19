import CharTwo.PointSeparation
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Descent of functions constant on geometric fibers

Suppose that a regular function on an affine variety is constant on
fibers of a dominant morphism. A Frobenius power of that function then
lies in the pullback of the rational function field. The proof first
tests the difference on the fiber product, then uses the equalizer
of the two inclusions into a tensor product of fields.
-/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

namespace Fiber
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  (f : B →ₐ[K] A) (a : A)

/-- The equations of the relative fiber product inside the absolute product. -/
def relation : Ideal (A ⊗[K] A) :=
  Ideal.span (Set.range (fun b : B => includeLeft (S := K) (f b) - includeRight (f b)))

theorem relation_le {C : Type} [CommRing C] [Algebra K C] (p : A ⊗[K] A →ₐ[K] C) :
    relation f ≤ RingHom.ker p ↔ (p.comp includeLeft).comp f = (p.comp includeRight).comp f := by
  rw [relation, Ideal.span_le]
  constructor
  · intro h
    apply AlgHom.ext
    intro b
    have he : p (includeLeft (S := K) (f b) - includeRight (f b)) = 0 := h ⟨b,rfl⟩
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  · rintro h _ ⟨b,rfl⟩
    change p (includeLeft (S := K) _ - includeRight _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun h b)

/-- Constancy on the geometric fibers. -/
def Constant : Prop :=
  ∀ p q : A →ₐ[K] K, p.comp f = q.comp f → p a = q a

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem difference (hc : Constant f a) :
    includeLeft (S := K) a - includeRight a ∈ (relation f).radical := by
  let : Algebra.FiniteType K (A ⊗[K] A) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (Algebra.FiniteType.baseChange A)
  apply (Vertex.vanishes_iff_radical K _ _).mp
  intro p hp
  rw [map_sub]
  exact sub_eq_zero.mpr (hc _ _ ((relation_le f p).mp hp))

variable [CharP K 2]

theorem power [Nontrivial A] (hc : Constant f a) :
    ∃ n : ℕ, ∀ {C : Type} [CommRing C] [Algebra K C] (p q : A →ₐ[K] C),
      p.comp f = q.comp f → p (a^(2^n : ℕ)) = q (a^(2^n : ℕ)) := by
  let : Nontrivial (A ⊗[K] A) :=
    (productMap (AlgHom.id K A) (AlgHom.id K A)).toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (A ⊗[K] A)) 2 (by decide)
  obtain ⟨n,hn⟩ := difference f a hc
  have h : (includeLeft (S := K) a - includeRight a) ^ (2^n : ℕ) ∈ relation f := by
    have he : 2^n = 2^n - n + n := (Nat.sub_add_cancel Nat.lt_two_pow_self.le).symm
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
  have eq : productMap p q ((includeLeft (S := K) a)^(2^n : ℕ) - (includeRight a)^(2^n : ℕ)) = 0 := le h
  rw [map_sub,map_pow,map_pow,AffineGroup.product_left,AffineGroup.product_right] at eq
  rw [map_pow,map_pow]
  exact sub_eq_zero.mp eq

theorem tensor_equalizer {F L : Type} [Field F] [Field L] [Algebra F L] {x : L}
    (he : x ⊗ₜ[F] (1 : L) = (1 : L) ⊗ₜ[F] x) : ∃ b : F, algebraMap F L b = x := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := L))
  have eq := congrArg (slice u) he
  rw [slice_tmul,slice_tmul,hu,one_smul,Algebra.smul_def,mul_one] at eq
  exact ⟨_,eq⟩

/-- Rational descent, without a separability or smoothness hypothesis on f. -/
theorem descend [IsDomain A] (hf : Function.Injective f) (hc : Constant f a) :
    ∃ (n : ℕ) (x y : B), y ≠ 0 ∧ f x = a^(2^n : ℕ) * f y := by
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
  obtain ⟨n,hn⟩ := power f a hc
  have hc' := hn p q he
  obtain ⟨z,hz⟩ := tensor_equalizer (F := F) (L := L)
    (x := algebraMap A L (a^(2^n : ℕ))) hc'
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective B z
  refine ⟨n,x,y,nonZeroDivisors.ne_zero hy,IsFractionRing.injective A L ?_⟩
  have hne : algebraMap B F y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr (nonZeroDivisors.ne_zero hy)
  have hh := congrArg (algebraMap F L) ((div_eq_iff hne).mp hxy)
  rw [map_mul, extend, extend, hz] at hh
  exact hh.trans (map_mul _ _ _).symm

/-- Density on the image suffices to detect functions constant on fibers. -/
theorem detect [IsDomain A] (S : Set (A →ₐ[K] K))
    (dense : ∀ b, (∀ p ∈ S, p (f b) = 0) → b = 0)
    (hc : Constant f a) (hz : ∀ p ∈ S, p a = 0) : a = 0 := by
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun b hb =>
    dense _ fun p _ => by rw [hb,map_zero]
  obtain ⟨n,x,y,hy,hxy⟩ := descend f a hf hc
  have hx : x = 0 := dense _ fun p hp => by
    rw [hxy, map_mul, map_pow, hz p hp, zero_pow (by simp : (2:ℕ)^n ≠ 0), zero_mul]
  rw [hx,map_zero] at hxy
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hxy.symm).resolve_right
    ((map_ne_zero_iff _ hf).mpr hy))

end Fiber
end
end CharTwo
