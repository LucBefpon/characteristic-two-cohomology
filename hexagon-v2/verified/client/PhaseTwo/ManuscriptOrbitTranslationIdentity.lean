import PhaseTwo.ManuscriptOrbitTranslationFiber

/-! # The two fibers over the identity in ambient coordinates -/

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


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
variable [Algebra.FiniteType K C] {red : G.Reductive} {x : Null G}

def sectionAtOne (redY : Y.Reductive) (y : Null Y) (R : Type) [CommRing R] [Algebra K R] :
    ordinary redY y →ₐ[K] R :=
  (Algebra.ofId K R).comp (origin redY y)

theorem value_one :
    value Y (fromOrbit redY y).rangeRestrict (sectionAtOne redY y R) = 1 := by
  change Point.extend (Algebra.ofId K R)
    (value Y (fromOrbit redY y).rangeRestrict (origin redY y)) = _
  rw [origin_value,map_one]

theorem value_injective :
    Function.Injective (value Y (fromOrbit redY y).rangeRestrict (R := R)) := by
  intro p q hp
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (fromOrbit redY y).rangeRestrict_surjective a
  exact DFunLike.congr_fun (congrArg Point.eval hp) b

theorem projected_value (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (p : ordinary redY y →ₐ[K] R) :
    value G (fromOrbit red x).rangeRestrict (p.comp (projection red redY he)) =
      π.point (value Y (fromOrbit redY y).rangeRestrict p) := by
  apply Point.ext
  apply AlgHom.ext
  intro c
  exact congrArg p (Subtype.ext (projection_ambient red redY he c))

theorem projected_one (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (p : ordinary redY y →ₐ[K] R) :
    p.comp (projection red redY he) = (sectionAtOne redY y R).comp (projection red redY he) ↔
    π.point (value Y (fromOrbit redY y).rangeRestrict p) = 1 := by
  rw [← (value_injective (redY := red) (y := x) (R := R)).eq_iff,
    projected_value,projected_value,value_one,map_one]

namespace Mark
variable (m : Mark red redY π x y F w)
include m

theorem quotient_one (p : Translation.ordinary redY y →ₐ[K] R) :
    let q := quotientIncl (fiber red π x).incl (Translation.ordinary redY y)
    p.comp q = (sectionAtOne redY y R).comp q ↔
      value Y (fromOrbit redY y).rangeRestrict p ∈ minus π F w R := by
  intro q
  constructor
  · intro h
    obtain ⟨z,⟨hz,he⟩,_⟩ := m.ordinary.transit _ _ h
    rw [he,value_one,mul_one]
    exact hz
  intro hz
  obtain ⟨u,⟨hu,hf⟩,_⟩ := m.ordinary.translate (sectionAtOne redY y R) _ hz
  rw [value_one,mul_one] at hu
  rwa [← value_injective hu]

end Mark
end PhaseTwo.ManuscriptOrbit.Translation
