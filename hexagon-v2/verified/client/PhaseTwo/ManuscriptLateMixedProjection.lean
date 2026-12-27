import PhaseTwo.ManuscriptLateMixedSlices

/-! # Corollary 12.5, intersecting the two images -/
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

theorem swap_map (f : R →ₐ[K] A) (g : S →ₐ[K] B) :
    (Algebra.TensorProduct.comm K A B).toAlgHom.comp (Algebra.TensorProduct.map f g) =
      (Algebra.TensorProduct.map g f).comp (Algebra.TensorProduct.comm K R S).toAlgHom := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b => rfl

theorem swap_apply (f : R →ₐ[K] A) (g : S →ₐ[K] B) (x : R ⊗[K] S) :
    (Algebra.TensorProduct.comm K A B) (Algebra.TensorProduct.map f g x) =
      Algebra.TensorProduct.map g f (Algebra.TensorProduct.comm K R S x) := DFunLike.congr_fun (swap_map f g) x

theorem swap_fixed (p : B →ₗ[K] B) (z : A ⊗[K] B) :
    Algebra.TensorProduct.comm K A B (p.lTensor A z) = p.rTensor A (Algebra.TensorProduct.comm K A B z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a b => rfl

theorem right_fixed [IsDomain B] [IsDomain S] [IsDomain (B ⊗[K] A)] [IsIntegrallyClosed S]
    (sep : G.separating) (hg : Function.Injective g) (q : B →ₗ[K] S)
    (hq : ∀ b, q (g b) = b) {z : A ⊗[K] B} {a b : R ⊗[K] S}
    (hz : (Algebra.TensorProduct.map f g).toRingHom.IsIntegralElem z)
    (hb : Algebra.TensorProduct.map f g b ≠ 0)
    (he : Algebra.TensorProduct.map f g a = Algebra.TensorProduct.map f g b * z) :
    (g.toLinearMap.comp q).lTensor A z = z := by
  apply (Algebra.TensorProduct.comm K A B).injective
  rw [swap_fixed]
  apply fixed sep hg q hq (a := Algebra.TensorProduct.comm K R S a) (b := Algebra.TensorProduct.comm K R S b) (g := f)
  · have ht := hz.map (Algebra.TensorProduct.comm K A B).toRingEquiv.toRingHom
    change ((Algebra.TensorProduct.comm K A B).toAlgHom.comp (Algebra.TensorProduct.map f g)).toRingHom.IsIntegralElem
      (Algebra.TensorProduct.comm K A B z) at ht
    rw [swap_map] at ht
    exact RingHom.IsIntegralElem.of_comp (f := (Algebra.TensorProduct.comm K R S).toRingEquiv.toRingHom) ht
  · rw [← swap_apply]
    exact (map_ne_zero_iff _ (Algebra.TensorProduct.comm K A B).injective).mpr hb
  rw [← swap_apply,← swap_apply,he,map_mul]

theorem sections (f : R →ₐ[K] A) (g : S →ₐ[K] B) (p : A →ₗ[K] R) (q : B →ₗ[K] S)
    (hp : ∀ a, p (f a) = a) (hq : ∀ b, q (g b) = b) :
    Function.LeftInverse (TensorProduct.map p q) (Algebra.TensorProduct.map f g) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b => rw [Algebra.TensorProduct.map_tmul,TensorProduct.map_tmul,hp,hq]

theorem joint (f : R →ₐ[K] A) (g : S →ₐ[K] B) (p : A →ₗ[K] R) (q : B →ₗ[K] S)
    (z : A ⊗[K] B) :
    Algebra.TensorProduct.map f g (TensorProduct.map p q z) =
    (f.toLinearMap.comp p).rTensor B ((g.toLinearMap.comp q).lTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a b => rfl

end
end PhaseTwo.ManuscriptLate.Mixed
