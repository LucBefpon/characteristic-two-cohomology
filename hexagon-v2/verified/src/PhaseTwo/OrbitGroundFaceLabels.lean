import PhaseTwo.OrbitGroundFaceIntrinsic
import PhaseTwo.OrbitGroundFaceDirect

/-! # Intrinsic labels are the active Galois orbits -/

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

include c in
theorem down_range (a : Label X U) :
    LinearMap.range (b.downEnd a.val) = (part a).map f.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact ⟨_,⟨b.lift y,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,b.down_map c a.property.1 x⟩

theorem ambient_image (a : Label X U) :
    a ∈ Set.range (b.ambient c) ↔ (part a).map f.toLinearMap ≠ ⊥ := by
  rw [b.ambient_range c,← b.down_range c a,ne_eq,ne_eq,LinearMap.range_eq_bot]

variable [FiniteDimensional K E] [IsGalois K E]
    (h : Cut s f P) (e : s.Index ≃ Label X U) (he : ∀ a, (e a).val = s.projection a)

include h he in
theorem ambient_active (a : s.Index) :
    e a ∈ Set.range (b.ambient c) ↔ a ∈ active s P := by
  rw [b.ambient_image,part,he]
  exact h.alive_iff a

def labels (h : Cut s f P) (e : s.Index ≃ Label X U) (he : ∀ a, (e a).val = s.projection a) :
    active s P ≃ Label Y V :=
  Equiv.ofBijective
    (fun a : active s P => ((b.ambient_active c h e he a.val).mpr a.property).choose) (by
      have hv (a : active s P) := ((b.ambient_active c h e he a.val).mpr a.property).choose_spec
      constructor
      · intro a z hz
        exact Subtype.ext (e.injective (((hv a).symm.trans
          (congrArg (b.ambient c) hz)).trans (hv z)))
      intro z
      obtain ⟨a,ha⟩ := e.surjective (b.ambient c z)
      let i : active s P := ⟨a,(b.ambient_active c h e he a).mp ⟨z,ha.symm⟩⟩
      exact ⟨i,(b.ambient c).injective ((hv i).trans ha)⟩)

theorem labels_ambient (a : active s P) :
    b.ambient c (b.labels c h e he a) = e a.val :=
  ((b.ambient_active c h e he a.val).mpr a.property).choose_spec

theorem labels_val (a : active s P) :
    (b.labels c h e he a).val = b.downEnd (s.projection a.val) := by
  rw [← he,← b.labels_ambient c h e he a,b.ambient_val,b.down_up]

theorem labels_part (a : active s P) :
    part (b.labels c h e he a) = imageRow s f a.val := by
  rw [← b.map_part c,b.labels_ambient,part,he]
  rfl

theorem labels_map (a : active s P) (x : R) :
    (b.labels c h e he a).val (f x) = f (s.projection a.val x) := by
  rw [b.labels_val,← he,b.down_map c (e a.val).property.1]

end Retraction

end
end PhaseTwo.OrbitGroundFace
