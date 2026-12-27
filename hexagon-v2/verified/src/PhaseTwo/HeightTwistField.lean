import PhaseTwo.HeightTwistClosed
import PhaseTwo.FrobeniusActionField

/-! # Intrinsic height under relative Frobenius over any field of characteristic two -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

open Relative
variable [CharP K 2] [Algebra.FiniteType K A]

theorem height_iso_closed [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {H : AffineGroup K B}
    (j : G.Isomorphism H) (red : G.Reductive) (redH : H.Reductive)
    (V : H.AlgebraAction R) :
    height red (V.alongHom j.hom) = height redH V := by
  obtain ⟨F⟩ := flag_existence K _ red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨b,hb⟩ := along_height j redH d V
  apply increasing_ext
  intro m
  rw [height_closed red _ d,height_closed redH _ b,hb]

open FrobeniusAction

variable {U : G.frobeniusTwist.AlgebraAction R}

theorem scalar_factor (L : Type) [Field L] [Algebra K L] [CharP L 2]
    (s : G.Smooth) (hu : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    (action L X).Over ((action L U).alongHom (baseIso (G := G) L s).hom)
      (G.extendField L).relativeFrobenius (AlgHom.id L (L ⊗[K] R)) := by
  let h := Scalar.Extends.original K L R
  let j := baseIso (G := G) L s
  let V := (action L U).alongHom j.hom
  have he (x : R) : V.ρ ((1 : L) ⊗ₜ[K] x) = change (G := G) s h (U.ρ x) :=
    congrArg (AlgebraAction.liftRight _ j.hom.pull) (action_scalar L U x)
  apply AlgebraAction.over_id_iff.mpr
  intro z
  change AlgebraAction.liftRight _ _ (V.ρ z) = _
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,he,change_square,
      AlgebraAction.over_id_iff.mp hu]
    exact congrArg (c • ·) (action_scalar L X x).symm

theorem twist_height (red : G.Reductive)
    (hu : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    height (twist_red red) U = half (height red X) := by
  let L := AlgebraicClosure K
  let h := Scalar.Extends.original K L R
  let j := baseIso (G := G) L red.smooth
  have hj := height_iso_closed j (twist_red (red.extendField L))
    ((twist_red red).extendField L) (action L U)
  apply increasing_ext
  intro m
  apply extend_injective h
  rw [half_space,height_scalar h (action_scalar L U),height_scalar h (action_scalar L X),
    ← hj,twist_closed (scalar_factor L red.smooth hu) (red.extendField L),half_space]

end
end PhaseTwo.HeightField
