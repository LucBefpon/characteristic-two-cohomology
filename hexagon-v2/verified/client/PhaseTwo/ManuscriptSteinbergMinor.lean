import PhaseTwo.ManuscriptSteinbergPresent

/-! # Principal determinants on selected weight coordinates -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace Highest
variable (V : Highest F) (S : Finset V.I)

def minor : A := ((V.ρ.pointMatrix V.b A G.generic).submatrix
  (fun i : ↥S => i.val) (fun i : ↥S => i.val)).det

def mass : F.P := ∑ i ∈ S, V.wt i

theorem minor_eval (g : G.Point K) :
    g.eval (V.minor S) =
      ((V.mat g).submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val)).det := by
  rw [minor,AlgHom.map_det]
  rfl

theorem minor_one : (1 : G.Point K).eval (V.minor S) = 1 := by
  rw [V.minor_eval,map_one,Matrix.submatrix_one _ Subtype.val_injective,Matrix.det_one]

theorem minor_torus (t : TorusPoints K F.rank) :
    (F.T.τ t).eval (V.minor S) = (character (V.mass S) t : K) := by
  have he : (V.mat (F.T.τ t)).submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val) =
      Matrix.diagonal (fun i : ↥S => (character (V.wt i.val) t : K)) := by
    ext i j
    rw [Matrix.submatrix_apply,V.torus,Matrix.diagonal_apply]
    by_cases h : i = j
    · subst i; simp
    simp only [ite_eq_right h,ite_eq_right (show i.val ≠ j.val from fun e => h (Subtype.ext e))]
  rw [V.minor_eval,he,Matrix.det_diagonal,Finset.prod_coe_sort S (fun i => (character (V.wt i) t : K)),mass]
  clear he
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,character_add,Units.val_mul,ih]

theorem minor_mul (g h : G.Point K)
    (hb : ∀ (i j : V.I), i ∈ S → j ∈ S → ∀ k ∉ S, V.mat g i k * V.mat h k j = 0) :
    (g*h).eval (V.minor S) = g.eval (V.minor S) * h.eval (V.minor S) := by
  rw [V.minor_eval,V.minor_eval,V.minor_eval,map_mul,← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  rw [Finset.sum_coe_sort S (fun k => V.mat g i.val k * V.mat h k j.val)]
  exact (Finset.sum_subset (Finset.subset_univ S)
    (fun k _ hk => hb i.val j.val i.property j.property k hk)).symm

open Polynomial in
theorem minor_root [Infinite K] {a : F.P} (q : F.Parameter a)
    (h : ∀ z, (q.u z * q.u (-z)).eval (V.minor S) =
      (q.u z).eval (V.minor S) * (q.u (-z)).eval (V.minor S)) (z : K) :
    (q.u z).eval (V.minor S) = 1 := by
  obtain ⟨p,hp⟩ := q.regular (V.minor S)
  have he : p * p.comp (-X) = 1 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_comp,eval_neg,eval_X,hp,hp,← h,← q.add,add_neg_cancel,q.zero,
      V.minor_one,eval_one]
  have hu : IsUnit p := IsUnit.of_mul_eq_one _ he
  have h0 : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hn := hp 0
  rw [q.zero,V.minor_one] at hn
  rw [← hp,← hn,eq_C_of_natDegree_eq_zero h0,eval_C,eval_C]


end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
