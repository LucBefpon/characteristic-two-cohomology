import CharTwo.OrbitPullback
import PhaseTwo.FieldTestDominant

/-! # Orbit ideals defined over a ground field and their simultaneous splitting -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}

/-- A subscheme over K whose scalar extension is the scheme-theoretic
image of the orbit map of a geometric point. The equality is on ideals
after extension and includes the reducedness requirement for the image
when the acting group is smooth. -/
def IsGeometric (j : B →+* C) (Y : (G.extendField L).AlgebraAction C) (I : Ideal B) : Prop :=
  ∃ q : C →ₐ[L] L, I.map j = RingHom.ker (Y.orbitAt q).toRingHom

/-- A Frobenius splitting on the Lie invariants that preserves restriction
to every geometrically reduced stable closed subscheme defined over K.
Stability is tested on L-points after extension, with L algebraically
closed in the application. -/
structure Simultaneous (X : G.AlgebraAction B) (j : B →+* C)
    (Y : (G.extendField L).AlgebraAction C)
    (S : ↥X.lieInvariants →+ ↥X.lieInvariants) : Prop where
  scalar : Scalar.Extends K L j
  compatible : FieldTest.Compatible scalar X Y
  reduced : IsReduced (L ⊗[K] A)
  one : S 1 = 1
  linear : ∀ x y, S (x^2*y) = x*S y
  preserves : ∀ I : Ideal B, (I.map j).IsRadical →
    (∀ g, ∀ x ∈ I.map j, Y.act g x ∈ I.map j) →
    ∀ x : X.lieInvariants, x.val ∈ I → (S x).val ∈ I

theorem Simultaneous.square (h : Simultaneous X j Y S) (x : X.lieInvariants) :
    S (x^2) = x := by
  simpa only [h.one,mul_one] using h.linear x 1

theorem Simultaneous.geometric (h : Simultaneous X j Y S)
    {I : Ideal B} (hI : IsGeometric j Y I) (x : X.lieInvariants) (hx : x.val ∈ I) :
    (S x).val ∈ I := by
  obtain ⟨q,hq⟩ := hI
  let := h.reduced
  refine h.preserves I ?_ ?_ x hx
  · rw [hq]
    rintro b ⟨n,hn⟩
    change Y.orbitAt q (b ^ n) = 0 at hn
    rw [map_pow] at hn
    exact IsNilpotent.eq_zero ⟨n,hn⟩
  rw [hq]
  intro g b hb
  change Y.orbitAt q b = 0 at hb
  change Y.orbitAt q (Y.act g b) = 0
  rw [orbitAt_act,hb,map_zero]
end
end PhaseTwo.OrbitFieldSplit
