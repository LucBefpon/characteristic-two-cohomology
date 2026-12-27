import PhaseTwo.OrbitGroundFaceSelect

/-! # The descended orbit blocks surviving restriction -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
variable [FiniteDimensional K E] [IsGalois K E]


def imageRow (s : System K E R I) (f : R →ₐ[K] S) (a : s.Index) : Submodule K S :=
  (s.piece a).map f.toLinearMap

namespace Cut
variable (h : Cut s f P)

theorem selected {a : s.Index} (ha : a ∈ active s P) {x : R} (hx : x ∈ s.piece a) :
    s.select (active s P) x = x := by
  obtain ⟨z,rfl⟩ := hx
  have e := LinearMap.congr_fun (s.select_projection (active s P) a) z
  rwa [ite_eq_left ha] at e

include h

theorem projection_eq {a : s.Index} (ha : a ∈ active s P) {x y : R} (he : f x = f y) :
    s.projection a x = s.projection a y := by
  have e := s.projection_select a (active s P)
  rw [ite_eq_left ha] at e
  exact (LinearMap.congr_fun e x).symm.trans
    ((congrArg (s.projection a) ((h.equal x y).mp he)).trans (LinearMap.congr_fun e y))

theorem killed {a : s.Index} (hn : a ∉ active s P) : imageRow s f a = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  exact (Submodule.mem_bot _).mpr (h.inactive hn z)

def rowEquiv {a : s.Index} (ha : a ∈ active s P) : s.piece a ≃ₗ[K] imageRow s f a :=
  LinearEquiv.ofBijective
    ((f.toLinearMap.domRestrict (s.piece a)).codRestrict (imageRow s f a)
      (fun x => ⟨x.val,x.property,rfl⟩))
    ⟨fun x y e => Subtype.ext
      (((s.mem_piece a x.val).mp x.property).symm.trans
        ((h.projection_eq ha (x := x.val) (y := y.val) (congrArg Subtype.val e)).trans
          ((s.mem_piece a y.val).mp y.property))),
      fun ⟨_,x,hx,hfx⟩ => ⟨⟨x,hx⟩,Subtype.ext hfx⟩⟩

theorem alive {a : s.Index} (ha : a ∈ active s P) : imageRow s f a ≠ ⊥ := by
  intro hz
  apply s.piece_ne a
  apply eq_bot_iff.mpr
  intro x hx
  have k : f x ∈ imageRow s f a := ⟨x,hx,rfl⟩
  rw [hz,Submodule.mem_bot] at k
  exact (Submodule.mem_bot _).mpr
    ((selected ha hx).symm.trans ((h.zero_iff x).mp k))

theorem alive_iff (a : s.Index) : imageRow s f a ≠ ⊥ ↔ a ∈ active s P :=
  ⟨fun z => Classical.byContradiction (fun e => z (h.killed e)),h.alive⟩

end Cut

end
end PhaseTwo.OrbitGroundFace
