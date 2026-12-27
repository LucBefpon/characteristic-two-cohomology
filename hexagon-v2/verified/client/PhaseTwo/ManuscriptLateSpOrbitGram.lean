import PhaseTwo.ManuscriptLateSpOrbitMatrix

/-! # Proposition 12.1, generic weighted frame on the orbit

Extend the ring of parameters to an algebraically closed field.
The diagonal weights on the first r columns admit nonzero square
roots, and the remaining columns can retain arbitrary nonzero scales.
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
open Minors
variable {L : Type} [Field L] [IsAlgClosed L]

theorem weighted_det (n : ℕ) (K : Type) [Field K] :
    (select n (Family n K) * Frame.weighted (Frame.input (letters K))).det ≠ 0 := by
  rw [Frame.weighted,← Matrix.mul_assoc,Matrix.det_mul,Matrix.det_diagonal]
  refine mul_ne_zero (Pf.frame_det _ (Frame.free_pivot _ (Minors.pivot K))).ne_zero ?_
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ Polynomial.X_ne_zero

theorem dim_nonzero (K : Type) [Field K] (j : Fin n) (hj : j.val < r) :
    dimWeight (diagonal K n) r j ≠ 0 := by
  rw [dimWeight,ite_eq_left hj]
  refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
  exact (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
    (show diagonal K n j.val ≠ 0 from MvPolynomial.X_ne_zero _)

theorem scales (f : Family n K →+* L) (hf : Function.Injective f) (r : ℕ) :
    ∃ c : Fin n → L, (∀ j, c j ≠ 0) ∧
      ∀ j, c j * units r j * c j = f (dimWeight (diagonal K n) r j) := by
  have h (j : Fin n) : ∃ a : L, a ≠ 0 ∧
      a * units r j * a = f (dimWeight (diagonal K n) r j) := by
    by_cases hj : j.val < r
    · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (f (dimWeight (diagonal K n) r j))
        (by decide : 0 < 2)
      refine ⟨a,fun h => ?_,by rw [units,ite_eq_left hj,mul_one,← pow_two,ha]⟩
      rw [h,zero_pow (by decide : 2 ≠ 0)] at ha
      exact (map_ne_zero_iff f hf).mpr (dim_nonzero K j hj) ha.symm
    exact ⟨1,one_ne_zero,by simp [units,hj,dimWeight]⟩
  choose c hc he using h
  exact ⟨c,hc,he⟩

omit [IsAlgClosed L] in
theorem complete_scaled (f : R →+* L) (hf : Function.Injective f) (Y : Rect n R)
    (hy : Y.transpose * sympJ R n * Y = 0) (hd : (select n R * Y).det ≠ 0)
    (c : Fin n → L) (hc : ∀ j, c j ≠ 0) :
    ∃ g : Mat n L, g.val * (select n L).transpose = Y.map f * Matrix.diagonal c := by
  have he : (select n R).map f = select n L := by ext; simp [select]
  have hi := congrArg (fun X : Matrix (Fin n) (Fin n) R => X.map f) hy
  have hj : (sympJ R n).map f = sympJ L n := transport f _
  simp only [Matrix.map_mul,Matrix.transpose_map,hj,Matrix.map_zero _ (map_zero f)] at hi
  have hd' := (map_ne_zero_iff f hf).mpr hd
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,he] at hd'
  let D := Matrix.diagonal c
  have hk : (Y.map f * D).transpose * sympJ L n * (Y.map f * D) = 0 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc D.transpose,Matrix.mul_assoc D.transpose,
      ← Matrix.mul_assoc _ (Y.map f) D,hi,Matrix.zero_mul,Matrix.mul_zero]
  have hu : IsUnit (select n L * (Y.map f * D)).det := by
    rw [← Matrix.mul_assoc,Matrix.det_mul,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd' (Finset.prod_ne_zero_iff.mpr fun j _ => hc j))
  obtain ⟨g,hg⟩ := Pf.complete hk hu
  exact ⟨g,Pf.agree_col _ _ hg⟩

theorem generic_origin [CharP K 2] (r : ℕ) (f : Family n K →+* L) (hf : Function.Injective f) :
    ∃ g : Mat n L, (witness K n r).map f = g.val * origin n r L * g.val.transpose := by
  let Y := Frame.weighted (Frame.input (letters K (n := n)))
  let d := dimWeight (diagonal K n) r (n := n)
  obtain ⟨c,hc,he⟩ := scales f hf r
  obtain ⟨g,hg⟩ := complete_scaled f hf Y (Frame.weighted_isotropic _ (Minors.pivot K))
    (weighted_det n K) c hc
  refine ⟨g,?_⟩
  have h : (Matrix.diagonal d).map f =
      Matrix.diagonal c * Matrix.diagonal (units r) * Matrix.diagonal c := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp [d,he]
    simp [hij]
  rw [origin_mul,hg]
  change (gram Y d).map f = _
  simp only [gram,Matrix.map_mul,h,Matrix.transpose_map,Matrix.transpose_mul,
    Matrix.diagonal_transpose,Matrix.mul_assoc]

end
end PhaseTwo.ManuscriptLate.Sp
