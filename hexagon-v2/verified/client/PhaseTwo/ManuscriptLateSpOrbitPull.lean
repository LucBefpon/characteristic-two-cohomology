import PhaseTwo.ManuscriptLateSpOrbitMatrix
import PhaseTwo.ManuscriptLateSpReductive
import PhaseTwo.MultiplicityOrigins

/-! # Proposition 12.1, the orbit map in symmetric coordinates

A matrix Z corresponds to the involution 1 + ZJ. On any test
algebra the pullback of the coordinates is the congruence g Z gᵀ.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]

def onMatrices (K : Type) [Field K] (n : ℕ) : MatPoly (Letter n) K →ₐ[K] Coord K n :=
  evalMatrix (recovered (Symplectic.value (quotient K n)))

omit [IsAlgClosed K] in
theorem onMatrices_onto (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    Function.Surjective (onMatrices K n) := by
  have : Nontrivial (Coord K n) := (group K n).ε.toRingHom.domain_nontrivial
  let := charP_of_injective_algebraMap (algebraMap K (Coord K n)).injective 2
  let s := evalMatrix (K := K) (shifted (variableMatrix (Letter n) K))
  have he : (onMatrices K n).comp s = quotient K n := by
    rw [show s = _ from rfl,evalMatrix_comp]
    have h : (shifted (variableMatrix (Letter n) K)).map (onMatrices K n) =
        shifted ((variableMatrix (Letter n) K).map (onMatrices K n)) :=
      shifted_map (onMatrices K n).toRingHom _
    rw [h,onMatrices,variableMatrix_eval,shifted_recovered]
    exact (evalMatrix_unique _).symm
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) a
  exact ⟨s b,DFunLike.congr_fun he b⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem onMatrices_apply [Algebra K R] (g : (group K n).Point R) :
    g.eval.comp (onMatrices K n) = evalMatrix (recovered (points K n R g).val) := by
  rw [onMatrices,evalMatrix_comp]
  exact congrArg evalMatrix (recovered_map g.eval.toRingHom _)

abbrev orbitMap (x : Null (group K n)) :=
  (groupProjection (reductive K n) x).comp (onMatrices K n)

theorem orbitMap_onto (x : Null (group K n)) : Function.Surjective (orbitMap x) :=
  (groupProjection_surj (reductive K n) x).comp (onMatrices_onto _ _)

def orbitPull (x : Null (group K n)) :=
  ((groupPull (reductive K n) x).comp (Inversion.restrict (group K n).σ)).comp (onMatrices K n)

theorem orbit_zero (x : Null (group K n)) (b : MatPoly (Letter n) K) :
    orbitMap x b = 0 ↔ orbitPull x b = 0 := groupRes_zero _ x _

def Realizes (x : Null (group K n)) (Z : M n K) : Prop :=
  (points K n K (expPoint (reductive K n) x).val).val = shifted Z

theorem realizes_matrix {Z : M n K} (hs : Z.transpose = Z) (h : Z * sympJ K n * Z = 0) :
    ∃ x : Null (group K n), Realizes x Z := by
  let m : Mat n K := ⟨shifted Z,shifted_form hs h⟩
  let p := (points K n K).symm m
  have he : points K n K p = m := (points K n K).apply_symm_apply _
  have hp : p^2 = 1 := by
    apply (points K n K).injective
    rw [map_pow,map_one,he,pow_two]
    exact Subtype.ext (shifted_square h)
  obtain ⟨x,hx⟩ := (expEquiv (reductive K n)).surjective ⟨p,hp⟩
  change expPoint (reductive K n) x = _ at hx
  refine ⟨x,?_⟩
  rw [Realizes,hx]
  exact congrArg Subtype.val he

theorem orbitPull_test [Algebra K R] [CharP R 2] {x : Null (group K n)} {Z : M n K}
    (hx : Realizes x Z) (g : (group K n).Point R) :
    g.eval.comp (orbitPull x) = evalMatrix
      ((points K n R g).val * (algebraMap K R).mapMatrix Z * (points K n R g).val.transpose) := by
  let y := expPoint (reductive K n) x
  have he : (points K n R (base R y.val)).val = shifted ((algebraMap K R).mapMatrix Z) := by
    rw [← shifted_map,← show (points K n K y.val).val = shifted Z from hx]
    rfl
  rw [orbitPull,← AlgHom.comp_assoc,← AlgHom.comp_assoc,groupPull,atE,involution_orbit_test,
    onMatrices_apply,map_mul,map_mul,map_inv,Mat.mul,Mat.mul,he,shifted_mul,recovered_shifted]

end
end PhaseTwo.ManuscriptLate.Sp
