import PhaseTwo.ManuscriptLateMixedNormal

/-! # Corollary 12.5, normality on the slices of a product -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

def slice (g : S →ₐ[K] B) (y : H.Point K) : R ⊗[K] S →ₐ[K] R :=
  productMap (AlgHom.id K R) ((Algebra.ofId K R).comp (y.eval.comp g))

theorem slice_map (f : R →ₐ[K] A) (g : S →ₐ[K] B) (y : H.Point K) :
    (specialize A y).comp (Algebra.TensorProduct.map f g) = f.comp (slice g y) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b =>
    rw [AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,specialize_simple,
      AlgHom.comp_apply,slice,productMap_apply_tmul,AlgHom.id_apply,AlgHom.comp_apply,
      AlgHom.comp_apply,Algebra.ofId_apply,mul_comm,← Algebra.smul_def,map_smul]

theorem slice_apply (f : R →ₐ[K] A) (g : S →ₐ[K] B) (y : H.Point K) (z : R ⊗[K] S) :
    specialize A y (Algebra.TensorProduct.map f g z) = f (slice g y z) :=
  DFunLike.congr_fun (slice_map f g y) z

theorem slice_fixed (p : A →ₗ[K] A) (y : H.Point K) (z : A ⊗[K] B) :
    specialize A y (p.rTensor B z) = p (specialize A y z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a b => rw [LinearMap.rTensor_tmul,specialize_simple,specialize_simple,map_smul]

theorem fixed [IsDomain A] [IsDomain R] [IsDomain (A ⊗[K] B)] [IsIntegrallyClosed R]
    (sep : H.separating) (hf : Function.Injective f) (p : A →ₗ[K] R)
    (hp : ∀ a, p (f a) = a) {z : A ⊗[K] B} {a b : R ⊗[K] S}
    (hz : (Algebra.TensorProduct.map f g).toRingHom.IsIntegralElem z)
    (hb : Algebra.TensorProduct.map f g b ≠ 0)
    (he : Algebra.TensorProduct.map f g a = Algebra.TensorProduct.map f g b * z) :
    (f.toLinearMap.comp p).rTensor B z = z := by
  apply mul_left_cancel₀ hb
  apply sep.specialize_ext
  intro y
  rw [map_mul,map_mul,slice_apply,slice_fixed,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  by_cases h : slice g y b = 0
  · rw [h,map_zero,zero_mul,zero_mul]
  have hi := hz.map (specialize A y).toRingHom
  change ((specialize A y).comp (Algebra.TensorProduct.map f g)).toRingHom.IsIntegralElem
    (specialize A y z) at hi
  rw [slice_map] at hi
  have hi' : f.toRingHom.IsIntegralElem (specialize A y z) :=
    RingHom.IsIntegralElem.of_comp (f := (slice g y).toRingHom) hi
  have hj := congrArg (specialize A y) he
  rw [map_mul,slice_apply,slice_apply] at hj
  obtain ⟨v,hv⟩ := relative f.toRingHom hf hi' h hj
  change f v = _ at hv
  rw [← hv,hp]

end
end PhaseTwo.ManuscriptLate.Mixed
