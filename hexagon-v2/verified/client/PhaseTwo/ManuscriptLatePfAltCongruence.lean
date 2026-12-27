import PhaseTwo.ManuscriptLatePfAltRatio

/-! # Proposition 12.1, fourth and second powers on the alternating family

The columns entering the alternating Gram matrix contain the squares
of the free frame entries, but the first powers of the diagonal variables.
Consequently fourth-power agreement on free entries and square agreement
on diagonal multipliers suffice for an infinitesimal congruence.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Y : Rect n R} {I H : Col n}
variable [CharP R 2] [CharP S 2]

omit [CharP S 2] in
theorem scaled_square (Y : Rect n R) (w d : Fin n → R) (x : R →+* S) :
    (weightedSquare (Y * Matrix.diagonal w) d).map x =
      Y.map (x.comp (frobenius R 2)) * Matrix.diagonal (fun j => x (w j) ^ 2 * x (d j)) := by
  ext i j
  simp only [weightedSquare,Matrix.map_apply,Matrix.mul_diagonal,map_mul,RingHom.comp_apply,
    frobenius_def,map_pow,mul_assoc]

theorem weighted_moving (hy : Y.transpose * sympJ R n * Y = 0)
    (hu : IsUnit (select n R * Y).det) (w d : Fin n → R) (x y : R →+* S)
    (he : ∀ z, (y z ^ 2) ^ 2 = (x z ^ 2) ^ 2)
    (hw : ∀ j, y (w j) = x (w j)) (c : Fin n → S) (hc : ∀ j, c j ^ 2 = 1)
    (hd : ∀ j, y (d j) = c j * x (d j)) :
    ∃ g : Sp.Mat n S, First g ∧ (weightedSquare (Y * Matrix.diagonal w) d).map y =
      g.val * (weightedSquare (Y * Matrix.diagonal w) d).map x := by
  obtain ⟨g,hg,hy'⟩ := moving_frame hy hu (x.comp (frobenius R 2)) (y.comp (frobenius R 2))
    (fun z => by simpa only [RingHom.comp_apply,frobenius_def,map_pow] using he z) c hc
  refine ⟨g,hg,?_⟩
  rw [scaled_square,scaled_square,← Matrix.mul_assoc,hy',Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  congr 2
  funext j
  rw [hw,hd,mul_left_comm]

omit [CharP S 2] in
theorem square_action (Y : Rect n R) (d : Fin n → R) (x y : R →+* S) (g : Sp.Mat n S)
    (he : (weightedSquare Y d).map y = g.val * (weightedSquare Y d).map x) :
    (pointP (gram Y d)).map y = g.val * (pointP (gram Y d)).map x * g.val.transpose := by
  rw [gram_point]
  simp only [Matrix.map_mul,alternatingForm_map,Matrix.transpose_map,he,
    Matrix.transpose_mul,Matrix.mul_assoc]

variable (K) [CharP K 2]

theorem alt_action (n r : ℕ) (x y : Family n K →+* S)
    (he : ∀ z, (y z ^ 2) ^ 2 = (x z ^ 2) ^ 2) (ht : y Polynomial.X = x Polynomial.X)
    (c : Fin n → S) (hc : ∀ j, c j ^ 2 = 1)
    (hd : ∀ j : Fin n, y (Polynomial.C (diagonal K n j)) = c j * x (Polynomial.C (diagonal K n j))) :
    ∃ g : Sp.Mat n S, First g ∧ (pointP (witness K n r)).map y =
      g.val * (pointP (witness K n r)).map x * g.val.transpose := by
  let u := Frame.input (letters K (n := n))
  have hp : ∀ i, Frame.free u (e i) i = 1 := Frame.free_pivot u (Minors.pivot K)
  let w := fun j : Fin n => (Polynomial.X : Family n K) ^ weight (e j) j
  let d := dimWeight (diagonal K n) r (n := n)
  have hw (j) : y (w j) = x (w j) := by simp only [w,map_pow,ht]
  have hD (j) : y (d j) = c j * x (d j) := by
    unfold d
    rw [dimWeight,map_mul,map_mul,map_pow,map_pow,ht]
    split
    · rw [hd,mul_left_comm]
    simp
  obtain ⟨g,hg,hY⟩ := weighted_moving (Frame.isotropic _ hp) (frame_det _ hp)
    w d x y he hw c hc hD
  exact ⟨g,hg,square_action _ _ x y g hY⟩

theorem transport_alt [Algebra K S] {b : AltRing K n r} (hb : b ∈ Fixed K (alternating K n r))
    (x y : Family n K →ₐ[K] S)
    (he : ∀ z, (y z ^ 2) ^ 2 = (x z ^ 2) ^ 2) (ht : y Polynomial.X = x Polynomial.X)
    (c : Fin n → S) (hc : ∀ j, c j ^ 2 = 1)
    (hd : ∀ j : Fin n, y (Polynomial.C (diagonal K n j)) = c j * x (Polynomial.C (diagonal K n j))) :
    y (altFrame K n r b) = x (altFrame K n r b) := by
  obtain ⟨g,hg,h⟩ := alt_action K n r x.toRingHom y.toRingHom he ht c hc hd
  refine hb S (x.comp (altFrame K n r)) (y.comp (altFrame K n r)) g hg ?_
  change ((alternating K n r).map (altFrame K n r)).map y =
    g.val * ((alternating K n r).map (altFrame K n r)).map x * g.val.transpose
  rw [altFrame_image]
  exact h

end
end PhaseTwo.ManuscriptLate.Pf
