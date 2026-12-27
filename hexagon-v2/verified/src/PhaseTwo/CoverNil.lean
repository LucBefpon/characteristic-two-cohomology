import PhaseTwo.CoverInterpolation

/-!
# Detecting nilpotent differences on the scalar tensor product

On passage to any field, the two embeddings of the normal extension
differ by an automorphism. The result detects the nilradical, including
when the ground field is imperfect.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

theorem nil_of_fields {R : Type} [CommRing R] {x : R}
    (h : ∀ (D : Type) [Field D] (p : R →+* D), p x = 0) : IsNilpotent x := by
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro I hi
  let : I.IsPrime := hi
  let D := FractionRing (R ⧸ I)
  let i := algebraMap (R ⧸ I) D
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (R ⧸ I) D
  rw [map_zero]
  exact h D (i.comp (Ideal.Quotient.mk I))

variable [Normal K L]

theorem field_factor {D : Type} [Field D] (f : (L ⊗[K] B) →+* D) :
    ∃ (σ : L ≃ₐ[K] L) (g : B →+* D), ∀ z, f z = g (specialize σ B z) := by
  let : Algebra K D := (f.comp (algebraMap K (L ⊗[K] B))).toAlgebra
  let u : (L ⊗[K] B) →ₐ[K] D := { f with commutes' := fun _ => rfl }
  let g : B →ₐ[K] D := u.comp includeRight
  let l : L →ₐ[K] D := u.comp includeLeft
  let : Algebra L D := (g.toRingHom.comp (algebraMap L B)).toAlgebra
  let : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K D c = g (algebraMap L B (algebraMap K L c))
    rw [← IsScalarTower.algebraMap_apply K L B,g.commutes]
  let σ := l.restrictNormal' L
  have he (c : L) : g (algebraMap L B (σ c)) = f (c ⊗ₜ[K] (1 : B)) :=
    l.restrictNormal_commutes L c
  refine ⟨σ,g.toRingHom,fun z => ?_⟩
  change f z = g (specialize σ B z)
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul l b =>
    rw [specialize_tmul,map_mul,he]
    change _ = _ * f ((1 : L) ⊗ₜ[K] b)
    rw [← map_mul,tmul_mul_tmul,mul_one,one_mul]

theorem nil_detect {z : L ⊗[K] B}
    (h : ∀ σ : L ≃ₐ[K] L, IsNilpotent (specialize σ B z)) : IsNilpotent z := by
  apply nil_of_fields
  intro D _ f
  obtain ⟨σ,g,he⟩ := field_factor f
  rw [he]
  exact isNilpotent_iff_eq_zero.mp ((h σ).map g)

theorem nil_difference {x y : L ⊗[K] B}
    (h : ∀ σ : L ≃ₐ[K] L, specialize σ B x = specialize σ B y) : IsNilpotent (x-y) := by
  apply nil_detect
  intro σ
  rw [map_sub,h,sub_self]
  exact IsNilpotent.zero

end
end PhaseTwo.CoverField
