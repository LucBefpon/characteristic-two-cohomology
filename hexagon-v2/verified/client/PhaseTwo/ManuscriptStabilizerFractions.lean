import PhaseTwo.ManuscriptOrdinary
import PhaseTwo.RepCommon
import CharTwo.VertexOrbitOpenRelation

/-!
# Ordinary normalization inside the functions on the group

The stationary functions are exactly those admitting a fraction with
nonzero denominator in the conjugation image. To cancel the denominator
use group translations for ordinary invariance and the Leibniz rule for
the infinitesimal condition.
-/
namespace PhaseTwo.ManuscriptStabilizer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open Algebra.TensorProduct _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem pulled (red : G.Reductive) (x : Null G) (b : G.Involutions) :
    (group_inclusion red x (groupRes red x b)).val = groupPull red x b :=
  compare_pull (G.separating_of_smooth red.smooth) (group_model red x).equiv
    (group_model red x).base b

theorem image_mem (red : G.Reductive) (x : Null G) (b : G.Involutions) :
    groupPull red x b ∈ orbit_normal red x :=
  pulled red x b ▸ (group_inclusion red x (groupRes red x b)).property

theorem fractions (red : G.Reductive) (x : Null G) (a : A) :
    a ∈ orbit_normal red x ↔ ∃ b c : G.Involutions,
      groupPull red x c ≠ 0 ∧ a * groupPull red x c = groupPull red x b := by
  let := red.domain
  constructor
  · intro ha
    obtain ⟨b,c,hc,h⟩ := (group_normalization red x).birational ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (group_model red x).onto b
    obtain ⟨c,rfl⟩ := (group_model red x).onto c
    refine ⟨b,c,mt (groupRes_zero red x c).mpr hc,?_⟩
    rw [← pulled,← pulled]
    exact congrArg Subtype.val h
  rintro ⟨b,c,hc,h⟩
  have hb := image_mem red x b
  rw [← h] at hb
  constructor
  · intro g hg
    have he := hb.1 g hg
    rw [map_mul,(image_mem red x c).1 g hg] at he
    exact mul_right_cancel₀ hc he
  intro v hv
  have he := hb.2 v hv
  rw [Cartier.field_product,(image_mem red x c).2 v hv,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hc

theorem pull_injective (red : G.Reductive) (x : Null G) :
    Function.Injective ((groupAction red x).orbitAt (groupPoint red x)) :=
  (group_model red x).inj

end
end PhaseTwo.ManuscriptStabilizer
