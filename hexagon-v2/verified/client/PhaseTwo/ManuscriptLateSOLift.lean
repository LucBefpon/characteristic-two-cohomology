import PhaseTwo.ManuscriptLateSOParabolic

/-! # Corollary 12.4, lifting the parabolic to quadratic isometries -/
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

def lift (alt : Bool) (g : Mat n R) (v : Vec n R) : End n alt R :=
  Matrix.fromBlocks g 0 (Matrix.replicateRow (Tail alt) v) 1

def orth (alt : Bool) (A B C : Small n R) (s : Fin n → R) :=
  lift alt (parabolic A B C) ((E n R).mulVec s)

def Orthogonal (g : End n alt R) : Prop := Preserves g ∧ IsUnit g

theorem lift_one (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :
    lift alt (1 : Mat n R) 0 = 1 := by
  rw [lift,Matrix.replicateRow_zero,Matrix.fromBlocks_one]

theorem lift_fixed (g : Mat n R) (v : Vec n R) (i : Index n alt) (t : Tail alt) :
    lift alt g v i (.inr t) = (1 : End n alt R) i (.inr t) := by
  cases i <;> simp [lift,Matrix.one_apply]

theorem lift_unit (g : Sp.Mat n R) (v : Vec n R) (alt : Bool) :
    IsUnit (lift alt g.val v) := by
  rw [Matrix.isUnit_iff_isUnit_det,lift,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  exact Matrix.isUnit_det_of_left_inverse (Sp.Mat.left g)

theorem lift_action (g : Mat n R) (v : Vec n R) (x : Space n alt R) :
    (lift alt g v).mulVec x =
      Sum.elim (g.mulVec (x ∘ Sum.inl)) (fun i => v ⬝ᵥ (x ∘ Sum.inl) + x (.inr i)) := by
  rw [lift,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero,Matrix.one_mulVec]
  rfl

variable [CharP R 2]

theorem lift_norm {g : Mat n R} {w : Vec n R} (hv : alt = true → w = 0)
    (hq : ∀ x, quad (g.mulVec x) = quad x + (w ⬝ᵥ x)^2)
    (x : Space n alt R) : form ((lift alt g w).mulVec x) = form x := by
  rw [lift_action,form,form]
  change quad (g.mulVec (x ∘ Sum.inl)) +
    (∑ t : Tail alt, (w ⬝ᵥ (x ∘ Sum.inl) + x (.inr t)) ^ 2) = _
  simp only [hq,CharTwo.add_sq,sum_add_distrib,sum_const,card_univ,Tail,Fintype.card_fin]
  cases alt
  · simp only [Bool.false_eq_true,ite_false,one_smul]
    rw [add_assoc,← add_assoc (_ ^ 2),CharTwo.add_self_eq_zero,zero_add]
  simp [hv rfl]

theorem orth_preserves (h : A.transpose * B = 1) (hc : C.transpose = C)
    (hd : ∀ i, C i i = s i ^ 2) (hv : alt = true → s = 0) :
    Orthogonal (orth alt A B C s) := by
  let g : Sp.Mat n R := ⟨parabolic A B C,parabolic_symp h hc⟩
  exact ⟨⟨lift_fixed _ _,lift_norm (fun ha => by rw [hv ha,Matrix.mulVec_zero])
    (parabolic_quad h hc hd)⟩,lift_unit g _ _⟩

end
end PhaseTwo.ManuscriptLate.SO
