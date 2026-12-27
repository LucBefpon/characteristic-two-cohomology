import PhaseTwo.FrobeniusActionNatural

/-!
# Scalar extension of factored coactions

The comparison uses the tensor map on the algebra of functions on the
Frobenius twist. No field-point density or perfectness is needed.
-/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L D : Type} [Field L] [Algebra K L] [CharP L 2]
    [CommRing D] [Algebra L D] {e : R →+* D} [Algebra.FiniteType K A]
open AlgebraAction

def change (s : G.Smooth) (h : Scalar.Extends K L e) :
    R ⊗[K] Relative.Twist K A →+* D ⊗[L] Relative.Twist L (L ⊗[K] A) :=
  (liftRight D (baseIso (G := G) L s).hom.pull).toRingHom.comp
    (h.coactionMap (Relative.Twist K A))

theorem change_tmul (s : G.Smooth) (h : Scalar.Extends K L e) (r : R)
    (x : Relative.Twist K A) :
    change (G := G) s h (r ⊗ₜ[K] x) =
      e r ⊗ₜ[L] (baseIso (G := G) L s).hom.pull ((1 : L) ⊗ₜ[K] x) := by
  change liftRight D _ (h.coactionMap _ _) = _
  rw [h.coactionMap_tmul,liftRight,Algebra.TensorProduct.map_tmul]
  rfl

theorem change_gen (s : G.Smooth) (h : Scalar.Extends K L e) (r : R) (a : A) :
    change (G := G) s h (r ⊗ₜ[K] Relative.gen K A a) =
      e r ⊗ₜ[L] Relative.gen L (L ⊗[K] A) ((1 : L) ⊗ₜ[K] a) := by
  rw [change_tmul,baseIso_gen]

theorem change_square (s : G.Smooth) (h : Scalar.Extends K L e)
    (x : R ⊗[K] Relative.Twist K A) :
    liftRight D (G.extendField L).relativeFrobenius.pull (change (G := G) s h x) =
      h.coactionMap A (liftRight R G.relativeFrobenius.pull x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r b =>
    rw [change_tmul,liftRight,liftRight,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,baseIso_pull,Hom.scalarExtension_pull,h.coactionMap_tmul]
    rfl

theorem change_iff (s : G.Smooth) (h : Scalar.Extends K L e)
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction D} {V : (G.extendField L).frobeniusTwist.AlgebraAction D}
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hy : Y.Over V (G.extendField L).relativeFrobenius (AlgHom.id L D)) :
    (∀ x, V.ρ (e x) = change (G := G) s h (U.ρ x)) ↔
      ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x) := by
  constructor
  · intro he x
    rw [← over_id_iff.mp hy,he,change_square,over_id_iff.mp hx]
  intro he x
  apply liftRight_inj D _ ((G.extendField L).relativeFrobenius_injective (s.extendField L))
  rw [over_id_iff.mp hy,change_square,over_id_iff.mp hx,he]


theorem change_point (s : G.Smooth) (h : Scalar.Extends K L e)
    {U : G.frobeniusTwist.AlgebraAction R}
    {V : (G.extendField L).frobeniusTwist.AlgebraAction D}
    (he : ∀ x, V.ρ (e x) = change (G := G) s h (U.ρ x))
    {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
    (p : D →ₐ[L] T) (g : (G.extendField L).frobeniusTwist.Point T) :
    h.point (V.point p g) = U.point (h.point p)
      (G.frobeniusTwist.restrictPoint L T ((baseIso (G := G) L s).hom.point g)) := by
  apply AlgHom.ext
  intro r
  rw [Scalar.Extends.point_apply,V.point_def,U.point_def,he]
  generalize U.ρ r = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r a =>
    rw [change_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,Scalar.Extends.point_apply,
      restrictPoint_eval,Hom.point_eval]

end PhaseTwo.FrobeniusAction
