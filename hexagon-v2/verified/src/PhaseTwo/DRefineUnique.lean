import PhaseTwo.DScheme

/-! # Uniqueness of the lifted action on the actual normalization -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {Y Z : G.AlgebraAction C} {i : B →ₐ[K] C}


/-- The original action and inclusion are kept fixed. Only the equality at
ground points on the original functions is required of the candidate. -/
def Lift (X : G.AlgebraAction B) (i : B →ₐ[K] C) (Y : G.AlgebraAction C) : Prop :=
  ∀ (g : G.Point K) (a : B), Y.act g (i a) = i (X.act g a)

theorem lift_iff (sep : G.separating) : Lift X i Y ↔ X.Equivariant Y i :=
  ⟨equivariant_ground sep,fun h => Equivariant.on_act h⟩

theorem action_ext (sep : G.separating) (h : ∀ g, Y.act g = Z.act g) : Y = Z := by
  have hρ := AlgebraAction.ext_points sep h
  cases Y
  cases Z
  cases hρ
  rfl

/-- A birational inclusion admits at most one action extending the ground-point rule. -/
theorem unique_birational [IsDomain C] (sep : G.separating) (hi : Function.Injective i)
    (hfrac : ∀ z : C, ∃ a b : B, b ≠ 0 ∧ z * i b = i a)
    (h : Lift X i Y) (k : Lift X i Z) : Y = Z := by
  apply action_ext sep
  intro g
  apply AlgHom.ext
  intro z
  obtain ⟨a,b,hb,hz⟩ := hfrac z
  have hu : Function.Injective (X.act g) := by
    have e : (X.act g⁻¹).comp (X.act g) = AlgHom.id K B := by
      rw [← X.act_mul,inv_mul_cancel,X.act_one]
    exact Function.LeftInverse.injective (g := X.act g⁻¹) (fun t => DFunLike.congr_fun e t)
  apply mul_right_cancel₀ ((map_ne_zero_iff _ hi).mpr ((map_ne_zero_iff _ hu).mpr hb))
  calc
    _ = Y.act g (z * i b) := by rw [map_mul,h]
    _ = i (X.act g a) := by rw [hz,h]
    _ = Z.act g (z * i b) := by rw [hz,k]
    _ = _ := by rw [map_mul,k]

theorem unique_normalization (sep : G.separating) (n : Normalizes X Y i)
    (k : Lift X i Z) : Z = Y := by
  let := n.target
  exact unique_birational sep n.injective n.birational k ((lift_iff sep).mpr n.equivariant)

theorem normalization_iff_lift (sep : G.separating) (n : Normalizes X Y i) :
    Normalizes X Z i ↔ Lift X i Z := by
  refine ⟨fun h => (lift_iff sep).mpr h.equivariant,fun h => ?_⟩
  rw [unique_normalization sep n h]
  exact n

theorem existsUnique_lift (sep : G.separating) (n : Normalizes X Y i) : ∃! Z, Lift X i Z :=
  ⟨Y,(lift_iff sep).mpr n.equivariant,fun _ => unique_normalization sep n⟩

end
end PhaseTwo.DRefine
