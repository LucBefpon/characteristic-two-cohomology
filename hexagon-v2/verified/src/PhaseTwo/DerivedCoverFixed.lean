import PhaseTwo.DerivedCoverKernel

/-!
# Conjugation fixes all characters of the finite scheme kernel
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open _root_.PhaseTwo.Rep

variable {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {L : AffineGroup K B} {π : L.Hom G}

theorem kernel_conj (g : L.Point K) {x : L.Point R} (hx : π.point x = 1) :
    π.point ((conjugate g).point x) = 1 := by
  rw [conjugate_point,map_mul,map_mul,map_inv,hx,mul_one,inv_mul_cancel]

theorem KernelCharacter.conj {a : B} (ha : KernelCharacter π a) (g : L.Point K) :
    KernelCharacter π ((conjugate g).pull a) := by
  refine ⟨?_,?_⟩
  · change (1 : L.Point K).eval _ = _
    rw [← Hom.point_eval,map_one,Point.one_eval,ha.1,map_one]
  intro R _ _ x y hx hy
  rw [← Hom.point_eval,← Hom.point_eval,← Hom.point_eval,map_mul,
    ha.2 _ _ (kernel_conj g hx) (kernel_conj g hy)]

theorem KernelCharacter.fixed {X : Type} [Group X] {a : B} (ha : KernelCharacter π a)
    (hπ : π.pull.toRingHom.Finite) (hn : NoFiniteImage X) (u : X →* L.Point K)
    (x : X) {z : L.Point R} (hz : π.point z = 1) :
    (base R (u x)*z*(base R (u x))⁻¹).eval a = z.eval a := by
  let f (x : X) := kernelRestrict π ((conjugate (u x)⁻¹).pull a)
  have hf : (Set.range f).Finite := by
    apply (kernel_characters_finite (π := π) hπ).subset
    rintro _ ⟨y,rfl⟩
    exact ⟨_,ha.conj _,rfl⟩
  have hm (p q : X) (h : f p = f q) (y : X) : f (p*y) = f (q*y) := by
    dsimp only [f]
    rw [map_mul,map_mul,mul_inv_rev,mul_inv_rev,conjugate_mul,conjugate_mul,
      AlgHom.comp_apply,AlgHom.comp_apply]
    exact kernel_congr (kernel_conj (u y)⁻¹ (generic_kernel π)) h
  have he := hn.orbit hf hm x
  dsimp only [f] at he
  rw [map_one,inv_one,AffineGroup.conjugate_one,AlgHom.id_apply] at he
  have hv := kernel_congr hz he
  rw [← Hom.point_eval,conjugate_point,base_inv,inv_inv] at hv
  exact hv

end
end PhaseTwo.DerivedCover

