import PhaseTwo.ManuscriptOrbitTranslationOrdinary
import PhaseTwo.ManuscriptOrbitTranslationPresent

/-!
# Normality and the intermediate algebra

The ambient generators of the dual family prove that normality
ascends from the lower closure. For descent we use the full
scheme-centralizer description of the lower normalization.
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

include he in
theorem normal_ascends (hπ : CentralIsogeny π) (hn : IsIntegrallyClosed (GroupCoord red x)) :
    IsIntegrallyClosed (GroupCoord redY y) := by
  have h := central_fiber red hπ x he
  let f := inclusion red redY π x y he
  obtain ⟨m⟩ := h.average redY (expPoint redY y).property
  have hf (a : orbit_normal red x) : Fixed (fiber red π x).incl (f a).val :=
    (fixed_iff red hπ x _).mpr ⟨a,rfl⟩
  have hp (a : orbit_normal redY y) : ∃ c, (f c).val =
      project (fiber red π x).incl m.μ a.val := (fixed_iff red hπ x _).mp (h.fixed m a.property)
  obtain ⟨e,_⟩ := h.diagram m (φ := ambient redY y) (fun _ => rfl) le_rfl hf hp
  obtain ⟨I,fi,u,b,hd⟩ := e.dual
  apply (normal_iff redY y).mpr
  intro z hz
  let a : orbit_normal redY y := ⟨z,hz⟩
  change (orbit_normal redY y).val a ∈ _
  rw [← hd a,map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [map_mul]
  apply Subalgebra.mul_mem
  · let c := e.p (u i * a)
    exact (projection red redY he ⟨c.val,(normal_iff red x).mp hn c.property⟩).property
  exact ⟨b i,rfl⟩

theorem normality (hπ : CentralIsogeny π) :
    IsIntegrallyClosed (GroupCoord red x) ↔ IsIntegrallyClosed (GroupCoord redY y) ∧
      Function.Surjective (birational red redY he hπ) := by
  constructor
  · intro hn
    refine ⟨normal_ascends red redY he hπ hn,fun a => ?_⟩
    have hf := ((quotient_iff _ _ a.val).mp a.property).2
    obtain ⟨z,hz⟩ := (fixed_iff red hπ x a.val).mp hf
    exact ⟨⟨z.val,(normal_iff red x).mp hn z.property⟩,Subtype.ext hz⟩
  rintro ⟨hn,ho⟩
  apply (normal_iff red x).mpr
  intro a ha
  have h₁ := (normal_iff redY y).mp hn (inclusion red redY π x y he ⟨a,ha⟩).property
  have h₂ : Fixed (fiber red π x).incl (π.pull a) :=
    (fixed_iff red hπ x _).mpr ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨b,hb⟩ := ho ⟨π.pull a,(quotient_iff _ _ _).mpr ⟨h₁,h₂⟩⟩
  have e : b.val = a := hπ.pull_injective (congrArg (intermediate red redY π x y).val hb)
  exact e ▸ b.property

end PhaseTwo.ManuscriptOrbit.Translation
