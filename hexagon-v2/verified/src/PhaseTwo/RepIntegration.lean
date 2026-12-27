import PhaseTwo.RepUniqueness
import AstraSprint.FoldingLaws

/-!
# The integration and uniqueness clause of Theorem D

The line condition is stated using morphisms of affine group schemes
from the additive group. Its derivative is the tangent map evaluated on
the unit tangent of the additive group. The canonical point map is the
unique equivariant map meeting that condition and is bijective.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint Polynomial

def IntegratesGroups (f : Null G → {g : G.Point K // g ^ 2 = 1}) : Prop :=
  ∀ x : Null G, ∃ φ : (additiveLine K).Hom G,
    φ.tangent (lineArc K).tangent = x.val ∧
    ∀ t : K, φ.point (linePoint K t) = (f (scale x t)).val

omit [Algebra.FiniteType K A] in
theorem IntegratesGroups.lines {f : Null G → {g : G.Point K // g ^ 2 = 1}}
    (hf : IntegratesGroups f) : IntegrationLines f := by
  intro x
  obtain ⟨φ,hd,hφ⟩ := hf x
  let p : G.Point K[X] := ⟨φ.pull⟩
  have hp (t : K) : Point.specializeAt t p = φ.point (linePoint K t) :=
    (linePoint_ground t p).symm
  have h₀ : Point.specializeAt 0 p = 1 := by rw [hp,linePoint_zero,map_one]
  have h₁ (t : K) : (Point.specializeAt t p)⁻¹ = Point.specializeAt t p := by
    rw [hp,hφ]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (f _).property)
  refine ⟨p.toArc h₀ h₁,Eq.trans ?_ hd,fun t => (hp t).trans (hφ t)⟩
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,lineArc_unit,Arc.tangent_apply]
  rfl

theorem canonical_integrates (red : G.Reductive) : IntegratesGroups (expPoint red) := by
  intro x
  obtain ⟨c,hc,hs⟩ := integration_arc red x
  let p : G.Point K[X] := ⟨c.family⟩
  have hp (t : K) : Point.specializeAt t p = line red x t := hs t
  have hadd (s t : K) : Point.specializeAt (s+t) p =
      Point.specializeAt s p * Point.specializeAt t p := by
    rw [hp,hp,hp,line_add]
  refine ⟨pathHom p hadd,Eq.trans ?_ hc,fun t => (pathHom_ground p hadd t).trans (hp t)⟩
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,lineArc_unit,Arc.tangent_apply]
  rfl

theorem integration_characterization (red : G.Reductive)
    (f : Null G → {g : G.Point K // g ^ 2 = 1}) :
    (IntegrationEquivariant f ∧ IntegratesGroups f) ↔ f = expPoint red := by
  refine ⟨fun h => expPoint_unique red h.1 h.2.lines,?_⟩
  rintro rfl
  exact ⟨expPoint_equivariant red,canonical_integrates red⟩

theorem unique_integration (red : G.Reductive) :
    ∃! f : Null G → {g : G.Point K // g ^ 2 = 1},
      IntegrationEquivariant f ∧ IntegratesGroups f :=
  ⟨expPoint red,(integration_characterization red _).mpr rfl,
    fun f => (integration_characterization red f).mp⟩

theorem integration_bijective (red : G.Reductive)
    {f : Null G → {g : G.Point K // g ^ 2 = 1}}
    (he : IntegrationEquivariant f) (hf : IntegratesGroups f) : Function.Bijective f := by
  rw [(integration_characterization red f).mp ⟨he,hf⟩]
  exact (expEquiv red).bijective

end PhaseTwo.Rep
