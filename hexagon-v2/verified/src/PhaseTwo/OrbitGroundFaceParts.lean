import PhaseTwo.OrbitGroundFaceMinimal
import PhaseTwo.CartanProduct

/-! # Exact transport of intrinsic summands, their bidegree and product law -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)


namespace Retraction
variable (c : Canonical X U D)

theorem lift_injective : Function.Injective b.lift :=
  Function.LeftInverse.injective (g := f) b.right

theorem ambient_apply (a : Label Y V) (x : R) :
    (b.ambient c a).val x = b.lift (a.val (f x)) := rfl

theorem ambient_lift (a : Label Y V) (x : S) :
    (b.ambient c a).val (b.lift x) = b.lift (a.val x) := by
  rw [b.ambient_apply,b.right]

theorem ambient_part (a : Label Y V) :
    part (b.ambient c a) = (part a).map b.lift.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨f x,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,b.ambient_lift c a x⟩

theorem map_part (a : Label Y V) :
    (part (b.ambient c a)).map f.toLinearMap = part a := by
  rw [b.ambient_part]
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change f (b.lift x) ∈ part a
    rwa [b.right]
  intro x hx
  exact ⟨_,⟨x,hx,rfl⟩,b.right x⟩

def partEquiv (a : Label Y V) : part a ≃ₗ[K] part (b.ambient c a) :=
  ((part a).equivMapOfInjective b.lift.toLinearMap b.lift_injective).trans
    (LinearEquiv.ofEq _ _ (b.ambient_part c a).symm)

theorem partEquiv_apply (a : Label Y V) (x : part a) :
    (b.partEquiv c a x).val = b.lift x.val := rfl

theorem part_grade (a : Label Y V) (k : ℤ × ℕ) :
    part a ≤ V k.1 ⊓ F k.2 ↔ part (b.ambient c a) ≤ U k.1 ⊓ D k.2 := by
  rw [b.ambient_part]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact ⟨(b.grade k.1 x).mpr (h hx).1,(b.degree k.2 x).mpr (h hx).2⟩
  intro h x hx
  have hm := h (show b.lift x ∈ (part a).map b.lift.toLinearMap from ⟨x,hx,rfl⟩)
  exact ⟨(b.grade k.1 x).mp hm.1,(b.degree k.2 x).mp hm.2⟩

theorem part_occurs (a z w : Label Y V) :
    occurs a z w ↔ occurs (b.ambient c a) (b.ambient c z) (b.ambient c w) := by
  unfold occurs
  rw [b.ambient_part,b.ambient_part]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    change (b.ambient c w).val (b.lift x * b.lift y) ≠ 0
    rw [← map_mul,b.ambient_lift]
    exact fun e => h (b.lift_injective (e.trans (map_zero b.lift).symm))
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,h⟩
  refine ⟨x,hx,y,hy,?_⟩
  change (b.ambient c w).val (b.lift x * b.lift y) ≠ 0 at h
  rw [← map_mul,b.ambient_lift] at h
  exact fun e => h ((congrArg b.lift e).trans (map_zero b.lift))

end Retraction

end
end PhaseTwo.OrbitGroundFace
