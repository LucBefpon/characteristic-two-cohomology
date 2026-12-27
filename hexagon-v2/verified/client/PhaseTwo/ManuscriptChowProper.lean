import PhaseTwo.ManuscriptChowFamilyDim
import PhaseTwo.ManuscriptChowRelations

/-!
# Only integral families of the expected dimension are needed for rational equivalence
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable {r : R →ₐ[F] A} {t : A} {c : F} {I J : Ideal R} {L : Ideal A}

/-- An integral closed subvariety in X × A¹ of dimension dim X − 2
meeting both faces properly. Either intersection may be empty. -/
def ProperFamily (F : Type) [Field F] [Algebra F R] (I J : Ideal R) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra F A)
    (r : R →ₐ[F] A) (t : A), Generated F r t ∧ trdeg F A + 2 = trdeg F R ∧
      EndAt r t 0 I ∧ EndAt r t 1 J

theorem EndAt.correct_dim [Algebra.FiniteType F A] [IsDomain A] (e : EndAt r t c I)
    (h : (codimThree F R).bound I) (l : ¬ (codimThree F R).lower I) :
    trdeg F A + 2 = trdeg F R := by
  have ht : I ≠ ⊤ := fun he => l (Or.inl he)
  rw [e.dimension ht,add_assoc,show (1 : Cardinal.{0})+2 = 3 by norm_num]
  exact (h.resolve_left ht).eq_of_not_lt fun hi => l (Or.inr hi)

theorem EndAt.proper_bound [Algebra.FiniteType F A] [IsDomain A] (e : EndAt r t c I)
    (h : trdeg F A + 2 = trdeg F R) : (codimThree F R).bound I := by
  by_cases ht : I = ⊤
  · exact Or.inl ht
  rw [e.dimension ht,add_assoc,show (1 : Cardinal.{0})+2 = 3 by norm_num] at h
  exact Or.inr h.le

variable [Algebra.FiniteType F R]

theorem ProperFamily.bounded (g : ProperFamily F I J) :
    (codimThree F R).bound I ∧ (codimThree F R).bound J := by
  obtain ⟨A,_,_,_,r,t,hg,hd,e,e'⟩ := g
  let := finite_generated hg
  exact ⟨e.proper_bound hd,e'.proper_bound hd⟩

variable (F R) in
theorem rational_eq_proper :
    rational F R = Submodule.span ℤ {z | ∃ (I J : Ideal R)
      (hi : (codimThree F R).bound I) (hj : (codimThree F R).bound J),
      ProperFamily F I J ∧ z = fundamental F I hi - fundamental F J hj} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨I,J,hi,hj,⟨A,hA,hD,hF,r,t,g,e,e'⟩,rfl⟩
    let := finite_generated g
    by_cases hd : trdeg F A + 2 = trdeg F R
    · apply Submodule.subset_span
      exact ⟨I,J,hi,hj,⟨A,hA,hD,hF,r,t,g,hd,e,e'⟩,rfl⟩
    have l : (codimThree F R).lower I := Classical.byContradiction fun hn => hd (e.correct_dim hi hn)
    have l' : (codimThree F R).lower J := Classical.byContradiction fun hn => hd (e'.correct_dim hj hn)
    rw [fundamental_lower F I hi l,fundamental_lower F J hj l',sub_zero]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro z ⟨I,J,hi,hj,⟨A,hA,hD,hF,r,t,g,_,e,e'⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨I,J,hi,hj,⟨A,hA,hD,hF,r,t,g,e,e'⟩,rfl⟩

end
end PhaseTwo.ManuscriptChow
