import PhaseTwo.AutoLiftGraph

/-! # Recover the automorphism of the common projection subring -/
namespace PhaseTwo.AutoLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {L : Type} [Field L] {S : Subring (L × L)}

def domain (S : Subring (L × L)) : Subring L :=
  ((RingHom.fst L L).comp S.subtype).range

def left (S : Subring (L × L)) : S →+* domain S :=
  ((RingHom.fst L L).comp S.subtype).rangeRestrict

namespace Graph
variable (h : Graph S)

def right : S →+* domain S :=
  ((RingHom.snd L L).comp S.subtype).codRestrict (domain S) (fun p => by
    obtain ⟨q,hq,he⟩ := h.forward _ p.property
    exact ⟨⟨q,hq⟩,he⟩)

include h

theorem equal (p q : S) : p.val.1 = q.val.1 ↔ p.val.2 = q.val.2 := by
  rw [← sub_eq_zero,← sub_eq_zero (a := p.val.2)]
  exact h.zero _ (S.sub_mem p.property q.property)

theorem left_bijective : Function.Bijective (left S) := by
  refine ⟨fun p q he => ?_,RingHom.rangeRestrict_surjective _⟩
  have hs : p.val.1 = q.val.1 := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext hs ((h.equal _ _).mp hs))

theorem right_bijective : Function.Bijective h.right := by
  constructor
  · intro p q he
    have hs : p.val.2 = q.val.2 := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext ((h.equal _ _).mpr hs) hs)
  intro z
  obtain ⟨p,rfl⟩ := h.left_bijective.surjective z
  obtain ⟨q,hq,he⟩ := h.backward _ p.property
  exact ⟨⟨q,hq⟩,Subtype.ext he⟩

def auto : domain S ≃+* domain S :=
  (RingEquiv.ofBijective (left S) h.left_bijective).symm.trans
    (RingEquiv.ofBijective h.right h.right_bijective)

theorem auto_left (p : S) : h.auto (left S p) = h.right p := by
  let e := RingEquiv.ofBijective (left S) h.left_bijective
  exact congrArg h.right (e.symm_apply_apply p)

theorem auto_spec (p : S) : (h.auto (left S p) : L) = p.val.2 := by
  rw [h.auto_left]
  rfl

theorem presentation : S = relation (domain S).subtype h.auto := by
  apply le_antisymm
  · intro p hp
    exact ⟨left S ⟨p,hp⟩,Prod.ext rfl (h.auto_spec ⟨p,hp⟩)⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,rfl⟩ := h.left_bijective.surjective a
  change ((left S p : L),(h.auto (left S p) : L)) ∈ S
  rw [h.auto_spec]
  exact p.property

end Graph
end
end PhaseTwo.AutoLift
