import PhaseTwo.OrbitGroundFaceAlgebra
import PhaseTwo.OrbitGroundFaceRetraction
import PhaseTwo.CartanProjectScalar

/-! # The section keeps every retained coefficient and deletes every other coefficient -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
open WeightBlock GroundSection
variable [CharP K 2] {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.frobeniusTwist.AlgebraAction R} {Y : G.frobeniusTwist.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
    {D : ℕ → Submodule K R} {Q : ℕ → Submodule K S} {f : R →ₐ[K] S}
    (b : Retraction X Y U V D Q f) (p : GroundSection.Isomorphism d X U D)
    [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist} (hs : UpperField.Matches F σ)
    (h : ∀ x, f x = 0 ↔ ∀ i : d.Λ, i.val ∈ face d P → project p i x = 0)


namespace Retraction

omit [Algebra.FiniteType K A] in
include h in
theorem read_preserved (i : d.Λ) (hi : i.val ∈ face d P) (x : R) :
    read d i (p.equiv (b.lift (f x))) = read d i (p.equiv x) := by
  have e : f (b.lift (f x)-x) = 0 := by rw [map_sub,b.right,sub_self]
  have hz := (project_zero p i _).mp ((h _).mp e i hi)
  rwa [map_sub,map_sub,sub_eq_zero] at hz

include red hs h

theorem read_missing (i : d.Λ) (hi : i.val ∉ face d P) (y : S) :
    read d i (p.equiv (b.lift y)) = 0 := by
  apply (project_zero p _ _).mp
  obtain ⟨x,rfl⟩ := b.strict.onto y
  let T := b.lift.toLinearMap.comp f.toLinearMap
  obtain ⟨r,hr⟩ := (diagonal_iff p red hs T).mp
    ((mem_endomorphisms _ _ _).mp (b.strict.commutant b.sectionLaw))
  have he (z : R) : project p i (T z) = r i • project p i z := LinearMap.congr_fun (hr i) z
  have hz : f (project p i x) = 0 :=
    (h _).mpr fun j hj => LinearMap.congr_fun (WeightBlock.disjoint p
      (show j ≠ i from fun e => hi (e ▸ hj))) x
  have ht : T (project p i x) = 0 := by
    change b.lift (f (project p i x)) = 0
    rw [hz,map_zero]
  have t := he (project p i x)
  rw [ht,map_zero,show project p i (project p i x) = project p i x from
    LinearMap.congr_fun (WeightBlock.idempotent p i) x] at t
  exact (he x).trans t.symm

theorem in_section (y : S) : p.equiv (b.lift y) ∈ sectionAlgebra d P :=
  fun i => fun hi => b.read_missing p red hs h i hi y

theorem lift_fixed (x : R) : b.lift (f x) = x ↔ p.equiv x ∈ sectionAlgebra d P := by
  refine ⟨fun e => e ▸ b.in_section p red hs h (f x),fun hx => ?_⟩
  apply read_ext p
  intro i
  by_cases hi : i.val ∈ face d P
  · exact b.read_preserved p h i hi x
  exact (b.read_missing p red hs h i hi _).trans ((section_iff _).mp hx i hi).symm

end Retraction

end
end PhaseTwo.OrbitGroundFace
