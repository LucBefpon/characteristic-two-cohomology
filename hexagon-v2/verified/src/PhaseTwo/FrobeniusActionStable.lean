import PhaseTwo.FrobeniusActionTower
import PhaseTwo.FrobeniusActionHeight
import PhaseTwo.HeightRational

/-!
# Rational subspaces for the Frobenius action

After identifying the two versions of the twist, both taking the inverse
image over K and taking the span over L preserve rational subspaces.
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
open HeightField
variable {U : G.frobeniusTwist.AlgebraAction R}
    {V : (G.extendField L).frobeniusTwist.AlgebraAction D}
    (s : G.Smooth) (h : Scalar.Extends K L e)
    (he : ∀ x, V.ρ (e x) = change (G := G) s h (U.ρ x))

include he in
theorem transported (x : R) :
    (V.alongHom (baseIso (G := G) L s).inv).ρ (e x) =
      h.coactionMap (Relative.Twist K A) (U.ρ x) := by
  let i := baseIso (G := G) L s
  change AlgebraAction.liftRight D i.inv.pull (V.ρ (e x)) = _
  rw [he]
  change AlgebraAction.liftRight D i.inv.pull (AlgebraAction.liftRight D i.hom.pull
    (h.coactionMap _ (U.ρ x))) = _
  generalize h.coactionMap _ (U.ρ x) = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [AlgebraAction.liftRight,AlgebraAction.liftRight,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,AlgHom.id_apply,AlgHom.id_apply]
    exact congrArg (fun c => b ⊗ₜ[L] c) (i.coordinates.symm_apply_apply a)

include he in
theorem upper_action (v : G.frobeniusTwist.Dual) (x : R) :
    V.rep.action ((baseIso (G := G) L s).inv.dual (upperDual L v)) (e x) =
      e (U.rep.action v x) := by
  rw [← AlgebraAction.alongHom_action]
  exact HeightField.upper_action h (transported s h he) v x

include he in
theorem ground_stable {W : Submodule L D}
    (hw : ∀ v, ∀ x ∈ W, V.rep.action v x ∈ W) :
    ∀ v, ∀ x ∈ ground h W, U.rep.action v x ∈ ground h W := by
  intro v x hx
  rw [mem_ground,← upper_action s h he]
  exact hw _ _ hx

include he in
theorem extended_stable {P : Submodule K R}
    (hp : ∀ v, ∀ x ∈ P, U.rep.action v x ∈ P) :
    ∀ v, ∀ x ∈ extendSpace h P, V.rep.action v x ∈ extendSpace h P := by
  intro v x hx
  let i := baseIso (G := G) L s
  obtain ⟨v,rfl⟩ := i.inv.dual_surjective i.coordinates.symm.injective v
  rw [← AlgebraAction.alongHom_action]
  exact HeightField.extended_stable h (transported s h he) hp v x hx

include s in
theorem height_ground_stable [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data)
    {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction D}
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hc : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) (m : ℤ) :
    ∀ v, ∀ x ∈ ground h (d.W Y.rep m), U.rep.action v x ∈ ground h (d.W Y.rep m) := by
  apply (stable_iff s hx _).mpr
  apply HeightField.ground_stable h hc
  intro u x hx
  exact d.W_rational Y.rep ((G.extendField L).separating_of_smooth (s.extendField L)) hx u

end PhaseTwo.FrobeniusAction
