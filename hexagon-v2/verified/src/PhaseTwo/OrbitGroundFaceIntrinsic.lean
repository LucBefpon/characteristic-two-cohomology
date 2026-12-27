import PhaseTwo.OrbitGroundFaceParts

/-! # The intrinsic block decomposition on the quotient -/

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
include c

theorem down_lift {T : Module.End K R} (h : T ∈ endomorphisms X U) (x : S) :
    b.lift (b.downEnd T x) = T (b.lift x) := by
  rw [b.down_apply,b.lift_commute c h,b.right]

include b in
theorem canonical : Canonical Y V F where
  commutes T hT W hW := b.up_inj (by
    rw [b.up_comp,b.up_comp,c.commutes _ (b.up_mem hT) _ (b.up_mem hW)])
  orthogonal := by
    intro a z hn
    apply b.up_inj
    rw [b.up_comp,b.up_zero]
    exact c.orthogonal (show b.ambient c a ≠ b.ambient c z from
      fun h => hn ((b.ambient c).injective h))
  separate := by
    intro x y h
    apply b.lift_injective
    apply c.separate
    intro a
    by_cases he : b.downEnd a.val = 0
    · rw [← b.down_lift c a.property.1,← b.down_lift c a.property.1,he]
      rfl
    obtain ⟨z,rfl⟩ := (b.ambient_range c a).mpr he
    rw [b.ambient_lift,b.ambient_lift,h z]
  finite x := by
    refine ((c.finite (b.lift x)).preimage_embedding (b.ambient c)).subset ?_
    intro a ha
    show (b.ambient c a).val (b.lift x) ≠ 0
    rw [b.ambient_lift]
    exact fun e => ha (b.lift_injective (e.trans (map_zero b.lift).symm))
  size a := by
    let := c.size (b.ambient c a)
    exact Module.Finite.equiv (b.partEquiv c a).symm
  unique a := by
    obtain ⟨k,hk,hu⟩ := c.unique (b.ambient c a)
    exact ⟨k,(b.part_grade c a k).mpr hk,fun l hl => hu l ((b.part_grade c a l).mp hl)⟩
  off a k hn x hx := by
    have h := c.off (b.ambient c a) k (fun h => hn ((b.part_grade c a k).mpr h))
      (b.lift x) ⟨(b.grade k.1 x).mpr hx.1,(b.degree k.2 x).mpr hx.2⟩
    rw [b.ambient_lift] at h
    exact b.lift_injective (h.trans (map_zero b.lift).symm)

theorem bidegree (a : Label Y V) :
    (b.canonical c).bidegree a = c.bidegree (b.ambient c a) :=
  ((b.canonical c).bidegree_eq a _).mpr ((b.part_grade c a _).mpr (c.joint _))

end Retraction

end
end PhaseTwo.OrbitGroundFace
