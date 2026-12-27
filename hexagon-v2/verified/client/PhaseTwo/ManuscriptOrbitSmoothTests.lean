import PhaseTwo.ManuscriptOrbitSmoothBounds

/-!
# One independent tangent direction for each signed root

On the cone use the first coefficient on each root line. For the
invariant spectrum retain it when the coordinate is invariant, and
use the second coefficient otherwise. The detecting function in
the latter case is the square of the coordinate.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

namespace Axes
variable (P : Axes d)

theorem delta (i j : d.signedRoots) :
    P.coor i (d.signedVector j) = if i = j then 1 else 0 := by
  split
  · subst j
    exact P.coor_self i
  · next h => exact P.coor_other _ (d.signedVector_weight j) (fun he => h (Subtype.ext he))

theorem line_test (i j : d.signedRoots) :
    coeffAt (P.axis j) 1 (lin G (P.coor i)) = if i = j then 1 else 0 := by
  rw [coeff_linear]
  exact P.delta i j

theorem square_test (i j : d.signedRoots) :
    coeffAt (P.axis j) 2 ((lin G (P.coor i))^2) = if i = j then 1 else 0 := by
  rw [sq,coeff_pair]
  change P.coor i (d.signedVector j) * P.coor i (d.signedVector j) = _
  rw [P.delta]
  split <;> simp

theorem square_first (i j : d.signedRoots) :
    coeffAt (P.axis j) 1 ((lin G (P.coor i))^2) = 0 := by
  rw [sq,(coeff_multiply _ _ _).1,CharTwo.add_self_eq_zero]

theorem linear_second (i j : d.signedRoots) :
    coeffAt (P.axis j) 2 (lin G (P.coor i)) = 0 := by
  let f := P.coor i
  have h (t) : (Polynomial.X * Polynomial.C (f (P.axis j).val)).eval t =
      ev (scale (P.axis j) t) (lin G f) := by
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,ev_lin]
    exact (map_smul f t _).symm
  rw [← coeff_at _ h,Polynomial.coeff_X_mul,Polynomial.coeff_C_of_ne_zero (by decide)]

def direction (red : G.Reductive) (i : d.signedRoots) :
    tangentSpace (extMark red ⟨0,G.local_rsq_zero⟩) :=
  if hi : Kills G (P.coor i) then extFirst red (P.axis i)
  else extSecond red (P.axis i) (P.no_linear_term red i hi)

theorem ext_test (red : G.Reductive) (i : d.signedRoots) :
    ∃ f : G.FirstExt, ∀ j, (P.direction red j).val f = if i = j then 1 else 0 := by
  by_cases hi : Kills G (P.coor i)
  · obtain ⟨f,hf⟩ := (linear_iff red _).mpr hi
    refine ⟨f,fun j => ?_⟩
    unfold direction
    split
    · change coeffAt _ 1 (evalExt red f) = _
      rw [hf,P.line_test]
    · next hj =>
      change coeffAt _ 2 (evalExt red f) = _
      rw [hf,P.linear_second,ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))]
  obtain ⟨f,hf⟩ := evalExt_sq_mem_range red (lin G (P.coor i))
  refine ⟨f,fun j => ?_⟩
  unfold direction
  split
  · next hj =>
    change coeffAt _ 1 (evalExt red f) = _
    rw [hf,P.square_first,ite_eq_right (show i ≠ j from fun e => hi (e.symm ▸ hj))]
  · change coeffAt _ 2 (evalExt red f) = _
    rw [hf,P.square_test]

include P in
theorem cone_bound :
    d.signedRoots.card ≤ finrank K (tangentSpace (atZero G)) ∧
      (finrank K (tangentSpace (atZero G)) = d.signedRoots.card →
        ∀ f : G.Cone, (∀ i, coeffAt (P.axis i) 1 f = 0) →
          ∀ v : tangentSpace (atZero G), v.val f = 0) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  rw [← Fintype.card_coe]
  exact lower (fun i => lineFirst (P.axis i)) (fun i => ⟨lin G (P.coor i),P.line_test i⟩)

theorem ext_bound (red : G.Reductive) :
    let u := extMark red ⟨0,G.local_rsq_zero⟩
    d.signedRoots.card ≤ finrank K (tangentSpace u) ∧
      (finrank K (tangentSpace u) = d.signedRoots.card →
        ∀ f : G.FirstExt, (∀ i, (P.direction red i).val f = 0) →
          ∀ v : tangentSpace u, v.val f = 0) := by
  let := ext_finite red
  rw [← Fintype.card_coe]
  exact lower _ (P.ext_test red)

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
