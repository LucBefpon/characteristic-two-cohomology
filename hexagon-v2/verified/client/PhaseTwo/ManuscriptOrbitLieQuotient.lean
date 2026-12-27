import PhaseTwo.ManuscriptOrbitLieBirational
import PhaseTwo.ManuscriptOrbitLieTorsor

/-!
# The quotient on the orbit closure and on its normalization

Both maps are finite fppf torsors with the same translating subgroup.
We use the rings with their specified natural maps from the nullcone.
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
open _root_.PhaseTwo.Span

structure Mark (red : G.Reductive) (redY : Y.Reductive) (π : Y.Hom G) (x : Null G)
    (y : Null Y) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P) where
  isogeny : CentralIsogeny π
  data : F.Data
  point : Y.Point K
  label : F.Implements point w.toLinearMap
  square : point^2 = 1
  isOpen : OpenAt F point
  conjugate : IsConj (expPoint redY y).val point
  related : lieImage π y = x

def ambient (redY : Y.Reductive) (y : Null Y) : Y.Cone →ₐ[K] normal redY y :=
  (pull redY y).codRestrict _ fun b => ordinary_le redY y ⟨b,rfl⟩

namespace Mark
variable (m : Mark red redY π x y F w)

include m

theorem estimates : Bounds redY π y F w :=
  bounds red redY m.isogeny m.data m.label m.square m.isOpen m.conjugate

theorem ordinary_torsor :
    Torsor (minus π F w) (pull redY y).rangeRestrict
      (quotientIncl (fiber red π x).incl (ordinary redY y)) := by
  let := intermediate_ft red redY m.related m.isogeny
  obtain ⟨q⟩ := frame_exists m.estimates.lower
  have h := stable_ordinary q redY m.isogeny
  apply torsor m.isogeny h (quotientIncl_injective _ _)
  intro a
  exact (q.fixed red redY m.isogeny m.related m.estimates (h.upper a.property)).symm.trans
    (quotientIncl_iff _ _ _)

theorem normalized_torsor :
    Torsor (minus π F w) (ambient redY y) (inclusion red redY m.related) := by
  let := normal_ft red x
  obtain ⟨q⟩ := frame_exists m.estimates.lower
  exact torsor m.isogeny (stable_normal q redY m.isogeny)
    (inclusion_injective red redY m.related m.isogeny)
    (q.projection red redY m.isogeny m.related m.estimates)

theorem normal_ascends (hn : IsIntegrallyClosed (Coord x.property)) :
    IsIntegrallyClosed (Coord y.property) := by
  obtain ⟨I,fi,b,p,he⟩ := m.normalized_torsor.generated
  apply (normal_iff redY y).mpr
  intro a ha
  let z : normal redY y := ⟨a,ha⟩
  change (normal redY y).val z ∈ _
  rw [← he z,map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [map_mul]
  apply Subalgebra.mul_mem
  · exact ordinary_map red redY m.related ⟨(p i z).val,
      (normal_iff red x).mp hn (p i z).property⟩
  exact ⟨b i,rfl⟩

theorem normality :
    IsIntegrallyClosed (Coord x.property) ↔ IsIntegrallyClosed (Coord y.property) ∧
      Function.Surjective (birational red redY m.related m.isogeny) := by
  constructor
  · intro hn
    refine ⟨m.normal_ascends hn,fun a => ?_⟩
    have hf := ((quotient_iff _ _ a.val).mp a.property).2
    obtain ⟨z,hz⟩ := (fixed_iff red m.isogeny x a.val).mp hf
    exact ⟨⟨z.val,(normal_iff red x).mp hn z.property⟩,Subtype.ext hz⟩
  rintro ⟨hn,ho⟩
  apply (normal_iff red x).mpr
  intro a ha
  have h₁ := (normal_iff redY y).mp hn (inclusion red redY m.related ⟨a,ha⟩).property
  have h₂ : Translation.Fixed (fiber red π x).incl (π.pull a) :=
    (fixed_iff red m.isogeny x _).mpr ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨b,hb⟩ := ho ⟨π.pull a,(quotient_iff _ _ _).mpr ⟨h₁,h₂⟩⟩
  have e : b.val = a :=
    m.isogeny.pull_injective (congrArg (intermediate red redY π x y).val hb)
  exact e ▸ b.property

end Mark

end PhaseTwo.ManuscriptOrbit.LieTranslation
