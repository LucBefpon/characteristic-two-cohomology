import PhaseTwo.RepDRational
import PhaseTwo.RepDFlag
import PhaseTwo.OrbitTangent
import PhaseTwo.D

/-!
# Rational map and specified isomorphism tests in Theorem D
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

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

theorem paired_domains (red : G.Reductive) : IsDomain G.Cone ∧ IsDomain G.Involutions := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p,_,he⟩ := rc.extend red
  obtain ⟨_,_,o,_⟩ := cascade_rows red rc he
  exact ⟨o.lie.domain,o.group.domain⟩

theorem full_function_fields (red : G.Reductive) :
    letI := (paired_domains red).1
    letI := (paired_domains red).2
    HasDominantEquivariantRationalMapSymm red ↔
      FunctionFieldMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∨
      FunctionFieldMap (G.coneAction red.smooth) (G.involutionAction red.smooth) := by
  let := (paired_domains red).1
  let := (paired_domains red).2
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  have s := G.separating_of_smooth red.smooth
  exact or_congr (dominant_iff_function_field s) (dominant_iff_function_field s)

theorem orbit_function_fields (red : G.Reductive) (x : Null G) :
    letI := coord_domain red x
    letI := group_domain red x
    OrbitRational red x ↔
      FunctionFieldMap (groupAction red x) (closureAction red.smooth x.property) ∨
      FunctionFieldMap (closureAction red.smooth x.property) (groupAction red x) := by
  let := coord_domain red x
  let := group_domain red x
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)
  let : Algebra.FiniteType K (GroupCoord red x) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
  have s := G.separating_of_smooth red.smooth
  exact or_congr (dominant_iff_function_field s) (dominant_iff_function_field s)

theorem exp_iso_without_action (red : G.Reductive) :
    ExpIsVarietyIso red ↔
      ∃ e : G.Involutions ≃ₐ[K] G.Cone,
        ∀ x : Null G, involutionEval (expPoint red x).1 (expPoint red x).2 =
          (coneEval x.1 x.2).comp e.toAlgHom := by
  constructor
  · exact fun ⟨e,_,h⟩ => ⟨e,h⟩
  rintro ⟨e,_⟩
  have h : ExpIsVarietyIso red ↔ CharTwo.ExtensionA204.ChowObstruction.AbstractVarietyIso K G :=
    (theoremD red).out 2 6
  exact h.mpr ⟨e⟩

end PhaseTwo.Rep
