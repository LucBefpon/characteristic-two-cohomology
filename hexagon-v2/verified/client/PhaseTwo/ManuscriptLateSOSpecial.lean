import PhaseTwo.ManuscriptLateSOPath

/-! # Corollary 12.4, the parabolic transformations belong to the special group -/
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

theorem orth_one (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :
    orth alt (1 : Small n R) 1 0 0 = 1 := by
  rw [orth,parabolic_one,Matrix.mulVec_zero,lift_one]

theorem special [CharP K 2] {A B C : Small n K} {s : Fin n → K}
    (h : A.transpose * B = 1) (hc : C.transpose = C)
    (hd : ∀ i, C i i = s i ^ 2) (hv : alt = true → s = 0) :
    Special (orth alt A B C s) := by
  have ha : IsUnit A.det := by
    rw [← Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse h
  obtain ⟨R,_,_,_,x,y,D,t,hu,hx,hy,hfx,hfy⟩ := matrix_path ha
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let H := D.transpose⁻¹
  have hH : D.transpose * H = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact hu)
  have ho (u : R →ₐ[K] K) : (D.map u).transpose * H.map u = 1 := by
    rw [← Matrix.transpose_map,← Matrix.map_mul,hH]
    exact map_one u.toRingHom.mapMatrix
  have he : H.map x = B := by
    have ht := ho x
    rw [hx] at ht
    exact (Matrix.inv_eq_right_inv ht).symm.trans (Matrix.inv_eq_right_inv h)
  have hf : H.map y = 1 := by
    have ht := ho y
    rwa [hy,Matrix.transpose_one,Matrix.one_mul] at ht
  let C' := t^2 • C.map (algebraMap K R)
  let s' := fun i => t * algebraMap K R (s i)
  have hc' : C'.transpose = C' := by
    rw [show C' = _ from rfl,Matrix.transpose_smul,← Matrix.transpose_map,hc]
  have hd' (i) : C' i i = s' i ^ 2 := by simp [C',s',hd,mul_pow]
  have hv' : alt = true → s' = 0 := by
    intro ht
    funext i
    simp [s',hv ht]
  refine connected (orth_preserves h hc hd hv) (orth alt D H C' s')
    (orth_preserves hH hc' hd' hv') x y ?_ ?_
  · unfold C' s'
    rw [scale_orth,hx,he,hfx,one_pow,one_smul]
    simp
  unfold C' s'
  rw [scale_orth,hy,hf,hfy,zero_pow (by decide : 2 ≠ 0),zero_smul]
  simp only [zero_mul]
  exact orth_one n alt K

end
end PhaseTwo.ManuscriptLate.SO
