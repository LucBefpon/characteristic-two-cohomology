import PhaseTwo.ManuscriptLatePfFixed

/-! # Proposition 12.1, infinitesimal congruences on the symplectic frame family -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Z : Mat n R} {I H : Col n}

theorem first_ratio [CharP S 2] (g : Sp.Mat n R) (x y : R →+* S)
    (he : ∀ z, y z ^ 2 = x z ^ 2) :
    First (Sp.Mat.map n y g * (Sp.Mat.map n x g)⁻¹) := by
  have hh : Sp.Mat.map n (frobenius S 2) (Sp.Mat.map n y g) =
      Sp.Mat.map n (frobenius S 2) (Sp.Mat.map n x g) :=
    Subtype.ext (Matrix.ext fun i j => he _)
  have hk : Sp.Mat.map n (frobenius S 2) (Sp.Mat.map n y g * (Sp.Mat.map n x g)⁻¹) = 1 := by
    rw [map_mul,map_inv,hh,mul_inv_cancel]
  exact fun i j => congrArg (fun t => t.val i j) hk

omit [CommRing R] in
theorem agree_col (g : Sp.Mat n S) (a : Matrix (Letter n) (Fin n) S)
    (h : ∀ i j, g.val i (e j) = a i j) :
    g.val * (select n S).transpose = a := by
  ext i j
  simp [Matrix.mul_apply,select,mul_ite,h]

theorem paired_frame [CharP S 2] {Y : Matrix (Letter n) (Fin n) R}
    (hy : Y.transpose * sympJ R n * Y = 0) (hd : IsUnit (select n R * Y).det)
    (x y : R →+* S) (he : ∀ z, y z ^ 2 = x z ^ 2) :
    ∃ g : Sp.Mat n S, First g ∧ Y.map y = g.val * Y.map x := by
  obtain ⟨g,hg⟩ := complete hy hd
  have h (z : R →+* S) : (Sp.Mat.map n z g).val * (select n S).transpose = Y.map z :=
    agree_col _ _ fun i j => congrArg z (hg i j)
  refine ⟨_,first_ratio g x y he,?_⟩
  rw [← h y,← h x,Sp.Mat.mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (Sp.Mat.map n x g).val,
    ← Sp.Mat.mul,inv_mul_cancel,Sp.Mat.one,Matrix.mul_one]

theorem gram_action {Y : Matrix (Letter n) (Fin n) R} (d : Fin n → R)
    (x y : R →+* S) (g : Sp.Mat n S) (hy : Y.map y = g.val * Y.map x)
    (hd : ∀ j, y (d j) = x (d j)) :
    (gram Y d).map y = g.val * (gram Y d).map x * g.val.transpose := by
  have he : (Matrix.diagonal d).map y = (Matrix.diagonal d).map x := by
    ext i j
    by_cases h : i = j
    · subst j; simp [hd]
    simp [h]
  simp only [gram,Matrix.map_mul,Matrix.transpose_map,he,hy,Matrix.transpose_mul,Matrix.mul_assoc]

variable (K) [CharP K 2]

theorem witness_action [CharP S 2] (n r : ℕ) (x y : Family n K →+* S)
    (he : ∀ z, y z ^ 2 = x z ^ 2) (ht : y Polynomial.X = x Polynomial.X)
    (hd : ∀ j, y (Polynomial.C (diagonal K n j)) = x (Polynomial.C (diagonal K n j))) :
    ∃ g : Sp.Mat n S, First g ∧ (witness K n r).map y =
      g.val * (witness K n r).map x * g.val.transpose := by
  let u := Frame.input (letters K (n := n))
  have hp : ∀ i, Frame.free u (e i) i = 1 := Frame.free_pivot u (Minors.pivot K)
  obtain ⟨g,hg,hY⟩ := paired_frame (Frame.isotropic _ hp) (frame_det _ hp) x y he
  refine ⟨g,hg,gram_action _ x y g ?_ ?_⟩
  · let D : Matrix (Fin n) (Fin n) (Family n K) :=
      Matrix.diagonal (fun j => Polynomial.X^(weight (e j) j))
    have hD : D.map y = D.map x := by
      ext i j
      by_cases h : i = j
      · subst j; simp [D,ht]
      simp [D,h]
    change (Frame.matrix (Frame.free u) * D).map y = g.val * (Frame.matrix (Frame.free u) * D).map x
    rw [Matrix.map_mul,Matrix.map_mul,hD,hY,Matrix.mul_assoc]
  intro j
  rw [dimWeight,map_mul,map_mul,map_pow,map_pow,ht]
  split
  · rw [hd]
  simp

theorem transport_fixed [CharP S 2] [Algebra K S] {b : Minors.RankRing K n r}
    (hb : b ∈ Fixed K (ordinary K n r)) (x y : Family n K →ₐ[K] S)
    (he : ∀ z, y z ^ 2 = x z ^ 2) (ht : y Polynomial.X = x Polynomial.X)
    (hd : ∀ j, y (Polynomial.C (diagonal K n j)) = x (Polynomial.C (diagonal K n j))) :
    y (frameMap K n r b) = x (frameMap K n r b) := by
  obtain ⟨g,hg,h⟩ := witness_action K n r x.toRingHom y.toRingHom he ht hd
  refine hb S (x.comp (frameMap K n r)) (y.comp (frameMap K n r)) g hg ?_
  change ((ordinary K n r).map (frameMap K n r)).map y =
    g.val * ((ordinary K n r).map (frameMap K n r)).map x * g.val.transpose
  rw [frame_ordinary]
  exact h

end
end PhaseTwo.ManuscriptLate.Pf
