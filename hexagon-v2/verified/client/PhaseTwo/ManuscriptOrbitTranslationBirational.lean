import PhaseTwo.ManuscriptOrbitTranslationImage

/-!
# The finite birational factor

The intermediate algebra lies inside the pullback of the normalization
of the lower closure, by invariance under the full preimage. Clearing
one denominator there proves equality of fraction fields.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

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


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    (red : G.Reductive) (redY : Y.Reductive) {x : Null G} {y : Null Y}
    (he : π.point (expPoint redY y).val = (expPoint red x).val)

abbrev intermediate (π : Y.Hom G) (x : Null G) (y : Null Y) :=
  quotient (fiber red π x).incl (ordinary redY y)

def birational (hπ : CentralIsogeny π) :
    ordinary red x →ₐ[K] intermediate red redY π x y :=
  (π.pull.comp (ordinary red x).val).codRestrict _ fun a =>
    (quotient_iff _ _ _).mpr ⟨(projection red redY he a).property,
      (fixed_iff red hπ x _).mpr ⟨⟨a.val,ordinary_le red x a.property⟩,rfl⟩⟩

theorem factorization (hπ : CentralIsogeny π) :
    (quotientIncl (fiber red π x).incl (ordinary redY y)).comp (birational red redY he hπ) =
      projection red redY he := rfl

theorem birational_injective (hπ : CentralIsogeny π) :
    Function.Injective (birational red redY he hπ) :=
  fun _ _ h => Subtype.ext (hπ.pull_injective (congrArg Subtype.val h))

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
  obtain ⟨b,c,hc,hh⟩ := (fractions red x z.val).mp z.property
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ b
  obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ c
  refine ⟨(fromOrbit red x).rangeRestrict b,(fromOrbit red x).rangeRestrict c,
    fun h => hc (congrArg Subtype.val h),Subtype.ext ?_⟩
  change a.val * π.pull (fromOrbit red x c) = π.pull (fromOrbit red x b)
  rw [← hz,← map_mul]
  exact congrArg π.pull hh

include he in
theorem intermediate_ft (hπ : CentralIsogeny π) :
    Algebra.FiniteType K (intermediate red redY π x y) := by
  let := ordinary_ft red x
  rw [← RingHom.finiteType_algebraMap,← (birational red redY he hπ).comp_algebraMap]
  exact (birational_finite red redY he hπ).finiteType.comp
    (RingHom.finiteType_algebraMap.mpr inferInstance)

end PhaseTwo.ManuscriptOrbit.Translation
