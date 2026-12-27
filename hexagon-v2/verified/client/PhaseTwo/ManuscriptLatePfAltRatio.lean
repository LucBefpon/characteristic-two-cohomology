import PhaseTwo.ManuscriptLatePfAltKernel

/-! # Proposition 12.1, simultaneous variation of the alternating frame

Each dual-number column multiplier occurs on both members of a
symplectic pair. The conjugated diagonal torus therefore supplies
the missing diagonal directions of the family.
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

def both (c : Fin n → R) (h : ∀ i, c i ^ 2 = 1) : Sp.Mat n R :=
  ⟨Matrix.diagonal (fun a => c (idx a)),by
    rw [Matrix.diagonal_transpose]
    ext a b
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : idx a = idx b
    · rw [he,mul_right_comm,← pow_two,h,one_mul]
    have hz : sympJ R n a b = 0 := by
      simp only [sympJ,blockAlt,Matrix.of_apply]
      split
      next h => exact (he (Fin.ext h.1)).elim
      rfl
    rw [hz,mul_zero,zero_mul]⟩

theorem both_first [CharP R 2] (c : Fin n → R) (h : ∀ i, c i ^ 2 = 1) :
    Sp.Mat.map n (frobenius R 2) (both c h) = 1 := by
  apply Subtype.ext
  ext a b
  change (Matrix.diagonal (fun i => c (idx i)) a b) ^ 2 = (1 : Mat n R) a b
  by_cases he : a = b
  · subst a
    simp [h]
  simp [he]

theorem both_select (c : Fin n → R) (h : ∀ i, c i ^ 2 = 1) :
    (both c h).val * (select n R).transpose = (select n R).transpose * Matrix.diagonal c := by
  ext a j
  simp only [both,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply,select,Matrix.of_apply]
  by_cases ha : a = e j
  · simp [ha,idx_e]
  simp [ha]

theorem moving_frame [CharP S 2] (hy : Y.transpose * sympJ R n * Y = 0)
    (hd : IsUnit (select n R * Y).det) (x y : R →+* S) (he : ∀ z, y z ^ 2 = x z ^ 2)
    (c : Fin n → S) (hc : ∀ i, c i ^ 2 = 1) :
    ∃ g : Sp.Mat n S, First g ∧ g.val * Y.map x = Y.map y * Matrix.diagonal c := by
  obtain ⟨g,hg⟩ := complete hy hd
  let u := Sp.Mat.map n x g
  let v := Sp.Mat.map n y g
  let F := Sp.Mat.map n (frobenius S 2)
  have hu : u.val * (select n S).transpose = Y.map x :=
    agree_col _ _ fun i j => congrArg x (hg i j)
  have hv : v.val * (select n S).transpose = Y.map y :=
    agree_col _ _ fun i j => congrArg y (hg i j)
  have hf : F v = F u := Subtype.ext (Matrix.ext fun i j => he _)
  have hb : F (both c hc) = 1 := both_first c hc
  have ht : F (v * both c hc * u⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,hf,hb,mul_one,mul_inv_cancel]
  refine ⟨v * both c hc * u⁻¹,fun i j => congrArg (fun z => z.val i j) ht,?_⟩
  rw [← hu,← hv,← Matrix.mul_assoc,← Sp.Mat.mul,mul_assoc (v * _),inv_mul_cancel,mul_one,Sp.Mat.mul,
    Matrix.mul_assoc,both_select,Matrix.mul_assoc]

end
end PhaseTwo.ManuscriptLate.Pf
