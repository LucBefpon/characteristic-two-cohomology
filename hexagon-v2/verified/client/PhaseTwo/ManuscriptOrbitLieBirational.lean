import PhaseTwo.ManuscriptOrbitLiePresent

/-!
# The finite birational step after the Lie translation quotient

The reduced lower coordinate ring injects into the fixed algebra.
The ambient square equations give finiteness. A denominator from
the lower normalized ring gives birationality.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open _root_.PhaseTwo.ManuscriptOrbit.Translation (quotientIncl quotient_iff
  quotientIncl_iff quotientIncl_injective)

variable (red : G.Reductive) (redY : Y.Reductive) (he : lieImage π y = x)

abbrev intermediate (π : Y.Hom G) (x : Null G) (y : Null Y) :=
  Translation.quotient (fiber red π x).incl (ordinary redY y)

def birational (hπ : CentralIsogeny π) : ordinary red x →ₐ[K] intermediate red redY π x y :=
  (π.pull.comp (ordinary red x).val).codRestrict _ fun a =>
    (quotient_iff _ _ _).mpr ⟨(projection red redY he a).property,
      (fixed_iff red hπ x _).mpr ⟨⟨a.val,ordinary_le red x a.property⟩,rfl⟩⟩

theorem factorization (hπ : CentralIsogeny π) :
    (quotientIncl (fiber red π x).incl (ordinary redY y)).comp (birational red redY he hπ) =
      projection red redY he := rfl

theorem birational_injective (hπ : CentralIsogeny π) :
    Function.Injective (birational red redY he hπ) :=
  fun _ _ h => Subtype.ext (hπ.pull_injective (congrArg Subtype.val h))

theorem projection_finite (hπ : CentralIsogeny π) :
    (projection red redY he).toRingHom.Finite := by
  let := π.pullN.toRingHom.toAlgebra
  let : Module.Finite G.Cone Y.Cone := ManuscriptLate.ConeDescent.finite redY red hπ
  let := (projection red redY he).toRingHom.toAlgebra
  let v : Y.Cone →ₛₗ[(pull red x).rangeRestrict.toRingHom] ordinary redY y :=
    { (pull redY y).rangeRestrict.toAddMonoidHom with
      map_smul' := fun c a => by
        apply Subtype.ext
        change pull redY y (π.pullN c * a) = π.pull (pull red x c) * pull redY y a
        rw [map_mul,pull_map red redY he] }
  exact Module.Finite.of_surjective v (pull redY y).rangeRestrict_surjective

theorem birational_finite (hπ : CentralIsogeny π) :
    (birational red redY he hπ).toRingHom.Finite := by
  let := ordinary_ft red x
  let := Algebra.FiniteType.isNoetherianRing K (ordinary red x)
  let := (projection red redY he).toRingHom.toAlgebra
  let := (birational red redY he hπ).toRingHom.toAlgebra
  let : Module.Finite (ordinary red x) (ordinary redY y) := projection_finite red redY he hπ
  let j := quotientIncl (fiber red π x).incl (ordinary redY y)
  let v : intermediate red redY π x y →ₗ[ordinary red x] ordinary redY y :=
    { j.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective v (quotientIncl_injective _ _)

theorem birational_fractions (hπ : CentralIsogeny π) (a : intermediate red redY π x y) :
    ∃ b c : ordinary red x, c ≠ 0 ∧
      a * birational red redY he hπ c = birational red redY he hπ b := by
  have hf := ((quotient_iff _ _ a.val).mp a.property).2
  obtain ⟨z,hz⟩ := (fixed_iff red hπ x a.val).mp hf
  obtain ⟨b,c,hc,hh⟩ := (fractions_lie red x z.val).mp z.property
  refine ⟨(pull red x).rangeRestrict b,(pull red x).rangeRestrict c,
    fun h => hc (congrArg Subtype.val h),Subtype.ext ?_⟩
  change a.val * π.pull (pull red x c) = π.pull (pull red x b)
  rw [← hz,← map_mul]
  exact congrArg π.pull hh

include he in
theorem intermediate_ft (hπ : CentralIsogeny π) :
    Algebra.FiniteType K (intermediate red redY π x y) := by
  let := ordinary_ft red x
  rw [← RingHom.finiteType_algebraMap,← (birational red redY he hπ).comp_algebraMap]
  exact (birational_finite red redY he hπ).finiteType.comp
    (RingHom.finiteType_algebraMap.mpr inferInstance)

end PhaseTwo.ManuscriptOrbit.LieTranslation
