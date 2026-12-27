import PhaseTwo.OrbitGroundFaceCorners

/-! # Minimal rational idempotents of a graded retract -/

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
open GaloisBlock.System

theorem up_below (T : Module.End K S) :
    (b.upEnd T).comp (b.lift.toLinearMap.comp f.toLinearMap) = b.upEnd T := by
  apply LinearMap.ext
  intro x
  change b.lift (T (f (b.lift (f x)))) = b.lift (T (f x))
  rw [b.right]

theorem up_minimal_iff (c : Canonical X U D) (T : Module.End K S) :
    Minimal (endomorphisms X U) (b.upEnd T) ↔ Minimal (endomorphisms Y V) T := by
  constructor
  · rintro ⟨h,i,n,m⟩
    refine ⟨(b.down_up T) ▸ b.down_mem h,b.up_inj ((b.up_comp T T).trans i),
      fun e => n ((congrArg b.upEnd e).trans b.up_zero),?_⟩
    intro W hw iw ew
    have hd := m (b.upEnd W) (b.up_mem hw) ((b.up_comp W W).symm.trans (congrArg b.upEnd iw))
      ((b.up_comp W T).symm.trans (congrArg b.upEnd ew))
    exact hd.imp (fun e => b.up_inj (e.trans b.up_zero.symm)) (fun e => b.up_inj e)
  rintro ⟨h,i,n,m⟩
  refine ⟨b.up_mem h,(b.up_comp T T).symm.trans (congrArg b.upEnd i),
    fun e => n (b.up_inj (e.trans b.up_zero.symm)),?_⟩
  intro W hw iw ew
  have hd : (b.downEnd W).comp T = b.downEnd W := by
    have e := (b.down_comp c hw (b.upEnd T)).symm.trans (congrArg b.downEnd ew)
    rwa [b.down_up] at e
  have hu : b.upEnd (b.downEnd W) = W := by
    rw [b.up_down c hw]
    calc
      _ = (W.comp (b.upEnd T)).comp (b.lift.toLinearMap.comp f.toLinearMap) := by rw [ew]
      _ = W.comp ((b.upEnd T).comp (b.lift.toLinearMap.comp f.toLinearMap)) := rfl
      _ = W := by rw [b.up_below,ew]
  have hm := m _ (b.down_mem hw) ((b.down_comp c hw W).symm.trans (congrArg b.downEnd iw)) hd
  exact hm.imp (fun e => hu.symm.trans ((congrArg b.upEnd e).trans b.up_zero))
    (fun e => hu.symm.trans (congrArg b.upEnd e))

def ambient (c : Canonical X U D) : Label Y V ↪ Label X U where
  toFun a := ⟨b.upEnd a.val,(b.up_minimal_iff c a.val).mpr a.property⟩
  inj' _ _ e := Subtype.ext (b.up_inj (congrArg Subtype.val e))

theorem ambient_val (c : Canonical X U D) (a : Label Y V) :
    (b.ambient c a).val = b.upEnd a.val := rfl

theorem up_down_label (c : Canonical X U D) (a : Label X U) (hn : b.downEnd a.val ≠ 0) :
    b.upEnd (b.downEnd a.val) = a.val := by
  have he : (b.downEnd a.val).comp (b.downEnd a.val) = b.downEnd a.val :=
    (b.down_comp c a.property.1 _).symm.trans (congrArg b.downEnd a.property.2.1)
  refine (a.property.2.2.2 _ (b.up_mem (b.down_mem a.property.1))
    ((b.up_comp _ _).symm.trans (congrArg b.upEnd he)) ?_).resolve_left
    (fun z => hn (b.up_inj (z.trans b.up_zero.symm)))
  rw [c.commutes _ (b.up_mem (b.down_mem a.property.1)) _ a.property.1,b.up_down c a.property.1,
    ← LinearMap.comp_assoc,a.property.2.1]

theorem ambient_range (c : Canonical X U D) (a : Label X U) :
    a ∈ Set.range (b.ambient c) ↔ b.downEnd a.val ≠ 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [b.ambient_val,b.down_up]
    exact z.property.2.2.1
  intro hn
  have he := b.up_down_label c a hn
  have hm := (b.up_minimal_iff c (b.downEnd a.val)).mp (he.symm ▸ a.property)
  exact ⟨⟨_,hm⟩,Subtype.ext he⟩

end Retraction

end
end PhaseTwo.OrbitGroundFace
