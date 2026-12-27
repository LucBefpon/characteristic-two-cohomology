import PhaseTwo.CoverTwistBase

/-! # Changing the target of a semilinear isomorphism -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D R S : Type}
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L}
    {X : AffineGroup L A} {Y : AffineGroup L B}
    {Z : AffineGroup L C} {W : AffineGroup L D}


namespace Transport
variable (u : Transport σ Y Z) (i : W.Isomorphism Z)

theorem change_scalar : Semi σ (u.ring.trans i.coordinates.toRingEquiv) := by
  intro c
  change i.hom.pull (u.ring (algebraMap L B c)) = _
  rw [u.scalar,i.hom.pull.commutes]

def change : Transport σ Y W where
  ring := u.ring.trans i.coordinates.toRingEquiv
  scalar := u.change_scalar i
  product := by
    intro R S _ _ _ _ v hv x y
    change i.inv.point (u.points hv (x*y)) =
      i.inv.point (u.points hv x) * i.inv.point (u.points hv y)
    rw [map_mul,map_mul]

/-- Extract the additive and multiplicative coordinate action and the
corresponding group automorphism on geometric points. -/
def toLift [Algebra K B] [IsScalarTower K L B] {A : Type}
    [CommRing A] [Algebra K A] {H : AffineGroup K A}
    (π : Y.Hom (H.extendField L)) (t : Transport σ Y Y)
    (h : ∀ a : A, t.ring (π.pull (1 ⊗ₜ[K] a)) = π.pull (1 ⊗ₜ[K] a)) :
    Lift π σ where
  auto := t.scalar.forget
  scalar := t.scalar
  base := h
  counit := t.counit
  points := t.points (show Semi σ σ.toRingEquiv from fun _ => rfl)
  eval := t.eval (show Semi σ σ.toRingEquiv from fun _ => rfl)

end Transport


end
end PhaseTwo.CoverTwist
