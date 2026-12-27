import PhaseTwo.CoverTwistScalar

/-! # Semilinear isomorphisms of affine groups -/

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


/-- A change of coordinates over a scalar automorphism, preserving
products on every pair of correspondingly changed test algebras. -/
structure Transport (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) (Z : AffineGroup L C) where
  ring : B ≃+* C
  scalar : Semi σ ring
  product : ∀ {R S : Type} [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {v : R ≃+* S} (hv : Semi σ v) (x y : Y.Point R),
    (⟨scalar.map hv (x*y).eval⟩ : Z.Point S) =
      (⟨scalar.map hv x.eval⟩ : Z.Point S) * ⟨scalar.map hv y.eval⟩

namespace Transport
variable (u : Transport σ Y Z) {v : R ≃+* S}

def points (hv : Semi σ v) : Y.Point R ≃* Z.Point S where
  toFun x := ⟨u.scalar.map hv x.eval⟩
  invFun y := ⟨u.scalar.symm.map hv.symm y.eval⟩
  left_inv x := Point.ext (u.scalar.inverse_map hv x.eval)
  right_inv y := Point.ext (u.scalar.map_inverse hv y.eval)
  map_mul' := u.product hv

theorem eval (hv : Semi σ v) (x : Y.Point R) (b : B) :
    (u.points hv x).eval (u.ring b) = v (x.eval b) :=
  u.scalar.map_apply hv x.eval b

def symm : Transport σ.symm Z Y where
  ring := u.ring.symm
  scalar := u.scalar.symm
  product hv x y := map_mul (u.points hv.symm).symm x y

theorem symm_points (hv : Semi σ v) :
    u.symm.points hv.symm = (u.points hv).symm := rfl

theorem counit (b : B) : Z.ε (u.ring b) = σ (Y.ε b) := by
  have hs : Semi σ σ.toRingEquiv := fun _ => rfl
  have h := u.eval hs 1 b
  rw [map_one] at h
  exact h

theorem map_generic {a : Y.Point R} {b : Z.Point S} (hv : Semi σ v)
    (hb : ∀ x : B, b.eval (u.ring x) = v (a.eval x)) : u.points hv a = b := by
  apply Point.ext
  apply AlgHom.ext
  intro c
  obtain ⟨x,rfl⟩ := u.ring.surjective c
  exact (u.eval hv a x).trans (hb x).symm

end Transport


end
end PhaseTwo.CoverTwist
