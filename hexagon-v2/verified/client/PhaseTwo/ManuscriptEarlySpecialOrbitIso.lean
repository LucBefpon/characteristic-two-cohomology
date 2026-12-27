import PhaseTwo.ManuscriptEarlySpecialTranslateIso
import PhaseTwo.OrbitPair

/-! # Translation on the two coordinate rings of every orbit closure -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

variable (x : Null (group K n))

theorem group_pull (a : loci K n) :
    groupPull (reductive K n) x a = pull (reductive K n) x (translate K a) := by
  apply (group K n).separating_of_smooth (reductive K n).smooth
  intro g
  rw [groupPull_apply,pull_apply,translate_pull K]
  rfl

theorem group_zero (a : loci K n) :
    groupRes (reductive K n) x a = 0 ↔
      AstraSprint.Orbit.quotient x.property (translate K a) = 0 := by
  rw [groupRes_zero,group_pull,
    AstraSprint.Orbit.quotient_orbit_iff (reductive K n).smooth]
  refine ⟨fun h g => ?_,fun h => ?_⟩
  · change g.eval (pull (reductive K n) x (translate K a)) = _
    rw [h,map_zero]
  apply (group K n).separating_of_smooth (reductive K n).smooth
  intro g
  rw [map_zero]
  exact h g

def onOrbit : GroupCoord (reductive K n) x →ₐ[K] AstraSprint.Orbit.Coord x.property :=
  Ideal.Quotient.liftₐ _ ((AstraSprint.Orbit.quotient x.property).comp (translate K))
    (fun a ha => (group_zero K x a).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ha))

theorem onOrbit_apply (a : loci K n) :
    onOrbit K x (groupRes (reductive K n) x a) =
      AstraSprint.Orbit.quotient x.property (translate K a) := rfl

theorem onOrbit_bijective : Function.Bijective (onOrbit K x) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ a
    exact (group_zero K x b).mpr
  intro a
  obtain ⟨b,rfl⟩ := AstraSprint.Orbit.quotient_surjective x.property a
  obtain ⟨c,rfl⟩ := translate_surjective K b
  exact ⟨_,onOrbit_apply K x c⟩

def orbitIso : GroupCoord (reductive K n) x ≃ₐ[K] AstraSprint.Orbit.Coord x.property :=
  AlgEquiv.ofBijective _ (onOrbit_bijective K x)

end
end PhaseTwo.Manuscript.Special
