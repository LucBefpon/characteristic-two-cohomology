import SpinCliffordTests
import PhaseTwo.ManuscriptLinearGroupCoordinates

/-!
# Regular equations on the spinor representation
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

theorem realizes_of_evaluations {I : Type} (u : I → (R →+* S))
    (sep : ∀ x y, (∀ i, u i x = u i y) → x = y) {P : Mat n R} {g : End n alt R}
    (h : ∀ i, Realizes (P.map (u i)) (g.map (u i))) : Realizes P g := by
  have test {M N : Mat n R} (e : ∀ i, (u i).mapMatrix M = (u i).mapMatrix N) : M = N :=
    Matrix.ext fun r s => sep _ _ fun i => congrArg (fun m : Mat n S => m r s) (e i)
  refine ⟨test (fun i => ?_),test (fun i => ?_),?_⟩
  · rw [map_mul,map_one]
    exact (h i).left
  · rw [map_mul,map_one]
    exact (h i).right
  intro x
  apply test
  intro i
  have he : u i ∘ g.mulVec x = (g.map (u i)).mulVec (u i ∘ x) := by
    funext j
    simp [Matrix.mulVec,dotProduct]
  rw [map_mul,map_mul]
  simp only [RingHom.mapMatrix_apply,phi_map,he]
  exact (h i).acts _

theorem realizes_of_injective (u : R →+* S) (hu : Function.Injective u)
    {P : Mat n R} {g : End n alt R}
    (h : Realizes (P.map u) (g.map u)) : Realizes P g :=
  realizes_of_evaluations (fun _ : Unit => u) (fun _ _ e => hu (e ())) (fun _ => h)

open PhaseTwo.ManuscriptLinearGroup (group)

abbrev spinorGL (K : Type) [Field K] (n : ℕ) := group K (Fintype.card (Bits n))

def value : (spinorGL K n).Point R →* Mat n R where
  toFun z := Matrix.reindexRingEquiv R (Fintype.equivFin (Bits n)).symm (ManuscriptLinearGroup.points K (Fintype.card (Bits n)) R z).val
  map_one' := by rw [map_one,Units.val_one,map_one]
  map_mul' x y := by rw [map_mul,Units.val_mul,map_mul]

theorem value_injective : Function.Injective (value (K := K) (n := n) (R := R)) := by
  intro x y h
  exact (ManuscriptLinearGroup.points K (Fintype.card (Bits n)) R).injective (Units.ext
    ((Matrix.reindexRingEquiv R (Fintype.equivFin (Bits n)).symm).injective h))

theorem value_extend (u : R →ₐ[K] S) (z : (spinorGL K n).Point R) :
    value (Point.extend u z) = (value z).map u := rfl

theorem value_exists {P : Mat n R} {g : End n alt R} (h : Realizes P g) :
    ∃ z : (spinorGL K n).Point R, value z = P := by
  let e := Matrix.reindexRingEquiv R (Fintype.equivFin (Bits n)).symm
  let p : (Mat n R)ˣ := ⟨P,rev P,h.right,h.left⟩
  let q := Units.map e.symm.toMonoidHom p
  refine ⟨(ManuscriptLinearGroup.points K (Fintype.card (Bits n)) R).symm q,?_⟩
  change e (ManuscriptLinearGroup.points K (Fintype.card (Bits n)) R ((ManuscriptLinearGroup.points K (Fintype.card (Bits n)) R).symm q)).val = P
  rw [MulEquiv.apply_symm_apply]
  exact e.apply_symm_apply _

variable [CharP K 2]

/-- A natural normalized implementer. Parity and injectivity are separate theorems. -/
structure Model (π : G.Hom (special K n alt)) where
  rep : ∀ (T : Type) [CommRing T] [Algebra K T], G.Point T →* Mat n T
  natural : ∀ {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    (u : T →ₐ[K] U) (x : G.Point T), rep U (Point.extend u x) = (rep T x).map u
  realizes : ∀ {T : Type} [CommRing T] [Algebra K T] (x : G.Point T),
    Realizes (rep T x) (toMatrix (π.point x))

theorem delta_map (M : Mat n R) (u : R →+* S) :
    (delta M).map u = delta (M.map u) := by
  change u.mapMatrix (parity n R * M - M * parity n R) = _
  rw [map_sub,map_mul,map_mul]
  simp only [RingHom.mapMatrix_apply,parity_map]
  rfl

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
