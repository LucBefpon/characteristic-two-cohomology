import PhaseTwo.ManuscriptLateSOComponent
import PhaseTwo.ChartAway

/-! # Corollary 12.4, a connected family through each parabolic transformation -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
variable {A B C : Small n R} {s : Fin n → R}
open CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Chart

def interpolate (A : Small n K) : Small n (Polynomial K) :=
  Matrix.of fun i j => Polynomial.X * Polynomial.C (A i j) +
    (1 - Polynomial.X) * Polynomial.C ((1 : Small n K) i j)

theorem interpolate_one (A : Small n K) :
    (interpolate A).map (Polynomial.aeval (1 : K)) = A := by
  ext i j
  simp [interpolate]

theorem interpolate_zero (A : Small n K) :
    (interpolate A).map (Polynomial.aeval (0 : K)) = 1 := by
  ext i j
  simp [interpolate]

theorem matrix_path {A : Small n K} (ha : IsUnit A.det) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : IsDomain R)
      (x y : R →ₐ[K] K) (D : Small n R) (t : R),
      IsUnit D.det ∧ D.map x = A ∧ D.map y = 1 ∧ x t = 1 ∧ y t = 0 := by
  let Z := interpolate A
  let d := Z.det
  let R := Localization.Away d
  let f := loc K d
  let a : Polynomial K →ₐ[K] K := Polynomial.aeval (1 : K)
  let b : Polynomial K →ₐ[K] K := Polynomial.aeval (0 : K)
  have hx : IsUnit (a d) := by
    rw [show a d = (Z.map a).det from RingHom.map_det a.toRingHom Z,interpolate_one]
    exact ha
  have hy : IsUnit (b d) := by
    rw [show b d = (Z.map b).det from RingHom.map_det b.toRingHom Z,interpolate_zero,
      Matrix.det_one]
    exact isUnit_one
  have hd : d ≠ 0 := fun h => hy.ne_zero (by rw [h,map_zero])
  let := IsLocalization.Away.isDomain R hd
  let x := awayLiftAlgHom a hx
  let y := awayLiftAlgHom b hy
  have he (u : R →ₐ[K] K) (c : Polynomial K →ₐ[K] K) (h : u.comp f = c) :
      (Z.map f).map u = Z.map c := by
    rw [← h]
    rfl
  refine ⟨R,inferInstance,inferInstance,inferInstance,x,y,Z.map f,f Polynomial.X,?_,?_,?_,?_,?_⟩
  · rw [← show f Z.det = (Z.map f).det from RingHom.map_det f.toRingHom _]
    exact loc_unit K d
  · exact (he x a (loc_eval hx)).trans (interpolate_one A)
  · exact (he y b (loc_eval hy)).trans (interpolate_zero A)
  · exact (DFunLike.congr_fun (loc_eval hx) _).trans (Polynomial.aeval_X _)
  exact (DFunLike.congr_fun (loc_eval hy) _).trans (Polynomial.aeval_X _)

theorem scale_orth [Algebra K R] (D H : Small n R) (C : Small n K) (s : Fin n → K)
    (t : R) (x : R →ₐ[K] K) :
    (orth alt D H (t^2 • C.map (algebraMap K R))
      (fun i => t * algebraMap K R (s i))).map x =
    orth alt (D.map x) (H.map x) (x t ^ 2 • C) (fun i => x t * s i) := by
  have he : (t^2 • C.map (algebraMap K R)).map x.toRingHom = x t ^ 2 • C := by
    ext i j
    simp
  change (orth _ _ _ _ _).map x.toRingHom = _
  rw [orth_map,he]
  simp

end
end PhaseTwo.ManuscriptLate.SO
