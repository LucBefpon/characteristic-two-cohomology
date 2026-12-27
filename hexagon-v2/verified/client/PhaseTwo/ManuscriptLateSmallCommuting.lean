import PhaseTwo.ManuscriptLateSmallScalar

/-! # Corollary 12.4, the primitive and tensor commutants -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem tensor_two (g h : Sp.Mat 1 R)
    (p : ∀ x, four x = g.val * four x * h.val.transpose) :
    ∃! u : R, u^2 = 1 ∧ g.val = u • (1 : M 1 R) ∧ h.val = u • (1 : M 1 R) := by
  have q (P : M 1 R) : P = g.val * P * h.val.transpose := by
    let x : Space 2 true R := Sum.elim ![P 0 0,P 1 1,P 0 1,P 1 0] Fin.elim0
    have he : four x = P := by
      ext i j
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> rfl
    exact he ▸ p x
  have he := commute g h (sympJ R 1) (q _)
  rw [Sp.square,Matrix.mul_one,Matrix.one_mul] at he
  have hh := Subtype.ext he
  subst h
  obtain ⟨u,⟨hu,hg⟩,hh⟩ := scalar_two g (fun x => q (three x))
  exact ⟨u,⟨hu,hg,hg⟩,fun v hv => hh v ⟨hv.1,hv.2.1⟩⟩

set_option maxHeartbeats 2500000 in
theorem scalar_four (g : Sp.Mat 2 R) (p : ∀ x, five x = g.val * five x * g.val.transpose) :
    ∃! u : R, u^2 = 1 ∧ g.val = u • (1 : M 2 R) := by
  let X (a b c d : R) : Space 2 false R := Sum.elim ![a,b,c,d] (fun _ => 0)
  have a := commute g g _ (p (X 1 0 0 0))
  have b := commute g g _ (p (X 0 1 0 0))
  have c := commute g g _ (p (X 0 0 1 0))
  have d := commute g g _ (p (X 0 0 0 1))
  have hz : g.val = g.val 0 0 • (1 : M 2 R) := by
    have e0 := congrArg (fun m : M 2 R => m 0 2) b
    have e1 := congrArg (fun m : M 2 R => m 0 0) d
    have e2 := congrArg (fun m : M 2 R => m 0 0) b
    have e3 := congrArg (fun m : M 2 R => m 1 3) a
    have e4 := congrArg (fun m : M 2 R => m 1 1) a
    have e5 := congrArg (fun m : M 2 R => m 1 1) c
    have e6 := congrArg (fun m : M 2 R => m 2 2) c
    have e7 := congrArg (fun m : M 2 R => m 2 2) b
    have e8 := congrArg (fun m : M 2 R => m 2 0) b
    have e9 := congrArg (fun m : M 2 R => m 3 3) a
    have e10 := congrArg (fun m : M 2 R => m 3 3) d
    have e11 := congrArg (fun m : M 2 R => m 3 1) a
    have e12 := congrArg (fun m : M 2 R => m 0 3) a
    have e13 := congrArg (fun m : M 2 R => m 0 2) c
    have e14 := congrArg (fun m : M 2 R => m 3 1) c
    simp only [Matrix.mul_apply,sum_four] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    simp [J₄,five,primitive,X] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    ext i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;> simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,← e12,← e13,← e14]
  exact ⟨_,⟨scalar_sq g 0 1 rfl hz,hz⟩,fun _ hu => scalar_unique 0 (hu.2.symm.trans hz)⟩

end
end PhaseTwo.ManuscriptLate.Small
