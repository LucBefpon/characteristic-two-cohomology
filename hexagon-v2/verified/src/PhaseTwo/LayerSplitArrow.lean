import PhaseTwo.LayerSplitCompatible

/-! # Rational restriction of maps to stable summands -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M N D : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
    {Z : H.Representation D} {i : M →ₗ[K] N} {f : N →ₗ[K] D}
    {P : Submodule K M} {Q : Submodule K N} {R : Submodule K D}
    {e : SplitExact V W Z i f}

def arrow (h : P.map i ≤ Q) : P →ₗ[K] Q :=
  (i.comp P.subtype).codRestrict _ fun x => h ⟨x.val,x.property,rfl⟩

theorem arrow_apply (h : P.map i ≤ Q) (x : P) : (arrow h x).val = i x.val := rfl

def restriction (h : V.CoeffStable P) : H.Representation P :=
  (V.induce P.subtype P.subtype_injective fun u x => by
    rw [Submodule.range_subtype]; exact h u _ x.property).choose

theorem restriction_test (h : V.CoeffStable P) : (restriction h).TestMap V P.subtype :=
  (Representation.intertwines_test _ _ _).mp
    (V.induce P.subtype P.subtype_injective fun u x => by
      rw [Submodule.range_subtype]; exact h u _ x.property).choose_spec

theorem restriction_action (h : V.CoeffStable P) (u : H.Dual) (x : P) :
    ((restriction h).action u x).val = V.action u x.val :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (restriction_test h)) u x).symm

theorem arrow_test (hp : V.CoeffStable P) (hq : W.CoeffStable Q)
    (hi : V.TestMap W i) (h : P.map i ≤ Q) :
    (restriction hp).TestMap (restriction hq) (arrow h) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply Subtype.ext
  rw [restriction_action,arrow_apply,arrow_apply,restriction_action]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hi) u x.val

namespace Compatible
variable (h : Compatible e P Q R)

theorem sequence : UniversalExact (restriction h.left) (restriction h.middle) (restriction h.right)
    (arrow h.inclusion) (arrow h.projection) := by
  apply universal_exact (arrow_test _ _ e.inclusion _) (arrow_test _ _ e.projection _)
  · intro x y he
    exact Subtype.ext (e.injective (congrArg Subtype.val he))
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx,he⟩ := h.left_inside.ge
        (show y.val ∈ Q ⊓ LinearMap.ker f from ⟨y.property,LinearMap.mem_ker.mpr
          (congrArg Subtype.val hy)⟩)
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
    rintro ⟨x,rfl⟩
    exact Subtype.ext ((e.exact _).mpr ⟨x.val,rfl⟩)
  intro z
  obtain ⟨y,hy,he⟩ := h.right_image.ge z.property
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

def split : SplitExact (restriction h.left) (restriction h.middle) (restriction h.right)
    (arrow h.inclusion) (arrow h.projection) where
  toUniversalExact := h.sequence
  retract := arrow h.retraction
  lift := arrow h.section_map
  retract_test := arrow_test _ _ e.retract_test _
  lift_test := arrow_test _ _ e.lift_test _
  left := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e.left x.val)
  right := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e.right x.val)
  zero := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e.zero x.val)
  total := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e.total x.val)

end Compatible
end
end PhaseTwo.LayerSplit
