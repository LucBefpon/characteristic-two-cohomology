import PhaseTwo.ManuscriptLateColumnExchange
import PhaseTwo.ManuscriptLateMinorDeterminant

/-! # Proposition 12.1, the ordinary symmetric rank schemes

The additional equations are the usual determinants of square
submatrices. At r = n the two ideals themselves coincide.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
open CharTwo.AffineGroup.Representation Symplectic

def rankIdeal (K : Type) [Field K] (n r : ℕ) : Ideal (MatPoly (Letter n) K) :=
  symmetricIdeal (sympJ K n) ⊔ Ideal.span {x | ∃ I H : Col n, I.card = r+1 ∧ H.card = r+1 ∧
    x = minor (variableMatrix (Letter n) K) I H}

theorem rankIdeal_determinants [CharP K 2] (n r : ℕ) :
    rankIdeal K n r = symmetricIdeal (sympJ K n) ⊔
      Ideal.span {x | ∃ a b : Fin (r+1) → Letter n,
        Function.Injective a ∧ Function.Injective b ∧
        x = ((variableMatrix (Letter n) K).submatrix a b).det} := by
  unfold rankIdeal
  congr 2
  ext x
  constructor
  · rintro ⟨I,H,hI,hH,rfl⟩
    refine ⟨I.orderEmbOfFin hI,H.orderEmbOfFin hH,(I.orderEmbOfFin hI).injective,
      (H.orderEmbOfFin hH).injective,?_⟩
    rw [← determinant _ (I.orderEmbOfFin hI).injective (H.orderEmbOfFin hH).injective,
      image_orderEmbOfFin_univ,image_orderEmbOfFin_univ]
  rintro ⟨a,b,ha,hb,rfl⟩
  exact ⟨univ.image a,univ.image b,by rw [card_image_of_injective _ ha]; simp,
    by rw [card_image_of_injective _ hb]; simp,(determinant _ ha hb).symm⟩

def Cut (r : ℕ) (Z : Matrix (Letter n) (Letter n) R) : Prop :=
  ∀ I H : Col n, r < I.card → minor Z I H = 0

theorem cut_of (Z : Matrix (Letter n) (Letter n) R)
    (h : ∀ I H : Col n, I.card = r+1 → H.card = r+1 → minor Z I H = 0) : Cut r Z := by
  intro I H hi
  induction I using Finset.induction_on generalizing H with
  | empty => simp at hi
  | @insert i I hi' ih =>
    by_cases he : (insert i I).card = H.card
    case neg => exact minor_wrong _ _ _ he
    by_cases hc : (insert i I).card = r+1
    · exact h _ _ hc (he.symm.trans hc)
    rw [card_insert_of_notMem hi'] at hi hc
    rw [minor_insert _ _ _ hi']
    exact sum_eq_zero fun j _ => by rw [ih _ (by omega),mul_zero]

variable [Algebra K R]

theorem rank_test (p : MatPoly (Letter n) K →ₐ[K] R) :
    rankIdeal K n r ≤ RingHom.ker p ↔
      (value p).transpose = value p ∧ value p * sympJ R n * value p = 0 ∧ Cut r (value p) := by
  rw [rankIdeal,sup_le_iff,symmetric_test,standard_form,Ideal.span_le,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    apply cut_of
    intro I H hi hh
    have he : p (minor (variableMatrix (Letter n) K) I H) = 0 := h ⟨I,H,hi,hh,rfl⟩
    exact (minor_map _ _ _ p.toRingHom).symm.trans he
  rintro h _ ⟨I,H,hi,_,rfl⟩
  exact (minor_map _ _ _ p.toRingHom).trans (h _ _ (by omega))

theorem redundant [CharP K 2] (n : ℕ) :
    rankIdeal K n n = symmetricIdeal (sympJ K n) := by
  let I := symmetricIdeal (sympJ K n)
  let p := Ideal.Quotient.mkₐ K I
  have he : I = RingHom.ker p := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have ht := (symmetric_test (sympJ K n) p).mp he.le
  rw [standard_form] at ht
  apply le_antisymm _ le_sup_left
  change rankIdeal K n n ≤ I
  rw [he,rank_test]
  refine ⟨ht.1,ht.2,?_⟩
  intro S H hs
  rcases subsingleton_or_nontrivial (MatPoly (Letter n) K ⧸ I) with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K (MatPoly (Letter n) K ⧸ I)).injective 2
  exact long_minor_zero (value p) (by rw [ht.1,ht.2]) S H hs

end
end PhaseTwo.ManuscriptLate.Minors
