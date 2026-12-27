import PhaseTwo.RepRootSubcentral
import PhaseTwo.Residual

/-!
# Linear coordinates on the transverse torus quotient
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup _root_.PhaseTwo.Residual
variable {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K R}
    {r : ℕ} (T : G.Torus r) (D : N.Torus r)
    (ι : N.Hom G) (hi : ι.ClosedImmersion) (q : N.Hom H)

include hi in
theorem maps_toral (h : ∀ t, ι.point (D.τ t) = T.τ t) (u : N.lie) :
    u ∈ subgroupLie D.τ.range ↔ ι.tangent u ∈ subgroupLie T.τ.range := by
  constructor
  · intro hu a ha
    rw [Hom.tangent_apply]
    apply hu
    rintro _ ⟨t,rfl⟩
    rw [← Hom.point_eval,h]
    exact ha _ ⟨t,rfl⟩
  intro hu a ha
  obtain ⟨b,rfl⟩ := hi a
  rw [← Hom.tangent_apply]
  apply hu
  rintro _ ⟨t,rfl⟩
  rw [← h,Hom.point_eval]
  exact ha _ ⟨t,rfl⟩

variable [CharP K 2]
theorem maps_square (x : N.lie) : ι.tangent (N.rsq x) = G.rsq (ι.tangent x) :=
  ι.tangent_sq x

structure LieProjection (T : G.Torus r) (H : AffineGroup K B) where
  map : G.lie →ₗ[K] H.lie
  ker : ∀ x ∈ subgroupLie (transverse T), map x = 0 ↔ x ∈ subgroupLie T.τ.range
  sq : ∀ x ∈ subgroupLie (transverse T), H.rsq (map x) = map (G.rsq x)
  onto : ∀ y, H.rsq y = 0 → ∃ x ∈ subgroupLie (transverse T), G.rsq x = 0 ∧ map x = y

include hi in
theorem lie_projection_of_maps (h : ∀ t, ι.point (D.τ t) = T.τ t)
    (hr : ι.tangent.range = subgroupLie (transverse T))
    (hk : q.tangent.ker = subgroupLie D.τ.range)
    (hl : Function.Surjective (lieImage q)) :
    ∃ P : LieProjection T H, ∀ x, P.map (ι.tangent x) = q.tangent x := by
  obtain ⟨e,he⟩ := ι.tangent.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (ι.inj_tangent hi))
  let L := q.tangent.comp e
  have hL (x : N.lie) : L (ι.tangent x) = q.tangent x :=
    congrArg q.tangent (LinearMap.congr_fun he x)
  refine ⟨⟨L,?_,?_,?_⟩,hL⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := hr.ge hx
    rw [hL,← LinearMap.mem_ker,hk,maps_toral T D ι hi h]
  · intro x hx
    obtain ⟨z,rfl⟩ := hr.ge hx
    rw [hL,← maps_square ι,← maps_square q,hL]
  intro y hy
  obtain ⟨x,hx⟩ := hl ⟨y,hy⟩
  refine ⟨_,hr.le ⟨x.val,rfl⟩,?_,?_⟩
  · rw [← maps_square ι,x.property,map_zero]
  rw [hL]
  exact congrArg Subtype.val hx


end PhaseTwo.Rep
