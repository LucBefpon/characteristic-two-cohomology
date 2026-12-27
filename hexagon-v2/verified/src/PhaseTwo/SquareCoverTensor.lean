import PhaseTwo.SquareCover

/-! # The inverse up to Frobenius after every affine base change -/
namespace PhaseTwo.SquareCover
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {R B : Type} [CommRing R] [CommRing B]
variable (K : Type) [Field K] [CharP K 2] [Algebra K R] [Algebra R B]
    {g : B →+* R} (h : Inverses (algebraMap R B) g) (S : Type) [CommRing S] [Algebra R S]
open Algebra.TensorProduct

include K h in
theorem tensor :
    ∃ u : S ⊗[R] B →+* S, Inverses (algebraMap S _) u ∧
      ∀ s b, u (s ⊗ₜ[R] b) = s^2 * algebraMap R S (g b) := by
  let := Algebra.compHom S (algebraMap K R)
  let := Algebra.compHom (S ⊗[R] B) (algebraMap K R)
  let f := RootExtension.square K S
  let := (f.toRingHom.comp (algebraMap R S)).toAlgebra
  let a : S →ₐ[R] Untwist K S := { f.toRingHom with commutes' := fun _ => rfl }
  let b : B →ₐ[R] Untwist K S :=
    { (Untwist.of K S).toRingHom.comp ((algebraMap R S).comp g) with
      commutes' := fun r => by
        change Untwist.of K S (algebraMap R S (g _)) = Untwist.of K S ((algebraMap R S r)^2)
        rw [h.over,map_pow] }
  let u := (Untwist.of K S).symm.toRingHom.comp
    (lift a b fun _ _ => Commute.all _ _).toRingHom
  have he (s : S) (y : B) : u (s ⊗ₜ[R] y) = s^2 * algebraMap R S (g y) := by
    change (Untwist.of K S).symm (lift a b _ (s ⊗ₜ[R] y)) = _
    rw [lift_tmul,map_mul]
    rfl
  refine ⟨u,⟨fun s => ?_,fun z => ?_⟩,he⟩
  · rw [algebraMap_apply,Algebra.algebraMap_self_apply,he,map_one,map_one,mul_one]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,AffineGroup.add_sq K]
  | tmul s y =>
    rw [he,algebraMap_apply,Algebra.algebraMap_self_apply,tmul_pow,mul_comm,
      ← Algebra.smul_def,TensorProduct.smul_tmul,Algebra.smul_def,h.under,mul_one]

def Universal (i : R →+* B) : Prop :=
  letI := i.toAlgebra
  ∀ (D : Type) [CommRing D] [Algebra R D], ∃ e : PrimeSpectrum (D ⊗[R] B) ≃ₜ PrimeSpectrum D,
    ∀ p, e p = PrimeSpectrum.comap (algebraMap D _) p

omit [Algebra R B] in
include K in
theorem universal {i : R →+* B} (j : Inverses i g) : Universal i := by
  let := i.toAlgebra
  intro D _ _
  obtain ⟨u,hu,_⟩ := tensor K (B := B) j D
  exact ⟨hu.homeo,fun _ => rfl⟩

end
end PhaseTwo.SquareCover
