import PhaseTwo.HeightScalarTower
import CharTwo.SymbolPairRepresentations

/-! # Compatibility of the intrinsic filtration with arbitrary extension fields -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

section
variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}

theorem along_intertwines (j : G.Isomorphism H) (V : H.AlgebraAction R) :
    j.Intertwines (V.alongHom j.hom).rep V.rep (LinearEquiv.refl K R) := by
  intro g x
  simp only [LinearEquiv.refl_apply,AlgebraAction.act_rep,AlgebraAction.act]
  rw [AlgebraAction.alongHom_point]
  rfl

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

theorem along_height (j : G.Isomorphism H) (red : H.Reductive)
    {F : G.Flag} (d : F.Data) (V : H.AlgebraAction R) :
    ∃ b : (j.moveFlag F).Data, ∀ m, d.W (V.alongHom j.hom).rep m = b.W V.rep m := by
  obtain ⟨b⟩ := (j.moveFlag F).data_exists red
  have hp : j.Preserves F (j.moveFlag F) :=
    ⟨fun x => (j.move_range F x).symm,fun x => (j.move_plus F x).symm⟩
  obtain ⟨c⟩ := hp.align red
  exact ⟨b,fun m => Submodule.ext fun x => c.W d b (along_intertwines j V) m x⟩
end

variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
  {Y : (G.extendField L).AlgebraAction S} (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

theorem extend_injective : Function.Injective (extendSpace h) :=
  Function.LeftInverse.injective (g := ground h) (ground_extend h)

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A]

include he

theorem height_scalar (red : G.Reductive) (m : ℤ) :
    extendSpace h ((height red X).space m) =
      (height (red.extendField L) Y).space m := by
  let E := AlgebraicClosure L
  obtain ⟨F⟩ := flag_existence E _ (red.extendField E)
  obtain ⟨d⟩ := F.data_exists (red.extendField E)
  let q := Scalar.Extends.original L E S
  obtain ⟨b,hb⟩ := along_height (G.towerIso L E) ((red.extendField L).extendField E)
    d (action E Y)
  apply extend_injective q
  rw [extend_comp h q,height_space (compose h q) (compose_action h q he (action_scalar E Y)) d red,
    hb,height_space q (action_scalar E Y) b]

theorem height_part (red : G.Reductive) (m : ℤ) (x : S) :
    x ∈ (height (red.extendField L) Y).space m ↔
      ∀ b : L →ₗ[K] K, h.part b x ∈ (height red X).space m := by
  rw [← height_scalar h he red,mem_extendSpace]

theorem height_original (red : G.Reductive) (m : ℤ) (x : R) :
    e x ∈ (height (red.extendField L) Y).space m ↔ x ∈ (height red X).space m := by
  rw [← height_scalar h he red,mem_ground_extend]

end
end PhaseTwo.HeightField
