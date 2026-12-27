import PhaseTwo.ManuscriptLinearMinor

/-! # Section 12, scalar equations for square-zero matrices -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


theorem pair_join (I : Sets n) : pairs I = I.image e ∪ I.image f := by
  induction I using Finset.induction_on with
  | empty => simp [pairs_empty]
  | @insert i I _ ih => rw [pairs_insert,image_insert,image_insert,ih,insert_union,union_insert]

variable [CharP R 2] (X : Sq n R)

theorem principal (I : Sets n) :
    minor X I I = (X.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n)).det := by
  have h := determinant X (I.orderEmbOfFin rfl).injective (I.orderEmbOfFin rfl).injective
  rw [image_orderEmbOfFin_univ] at h
  exact h.trans (Matrix.det_submatrix_equiv_self (I.orderIsoOfFin rfl).toEquiv
    (X.submatrix Subtype.val Subtype.val))

theorem scalar (h : r ≤ n) :
    Pf.scalar (polar X) r = X.charpoly.coeff (n-r) := by
  have hc := Matrix.charpoly_coeff_eq_sum_minors X r (by simpa using h)
  have hn : -(1:R) = 1 := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
  rw [Fintype.card_fin,hn,one_pow,one_mul] at hc
  rw [hc,Pf.scalar,Pf.subsets]
  exact sum_congr rfl fun I _ => by rw [pair_join,mixed,principal]

def Equations (X : Sq n R) : Prop :=
  X * X = 0 ∧ ∀ j, Pf.Wanted n j → X.charpoly.coeff (n-j) = 0

variable {X}

include K in
theorem relations [Algebra K R] [CharP K 2] (h : Equations X) : Pf.MatrixRelations (polar X) 0 := by
  have hs := (Pf.scalar_drop K (alternating X) (equation X h.1)).mpr
    (fun j hj => (scalar _ hj.bounds.2).trans (h.2 j hj))
  exact ⟨alternating X,Matrix.mulVec_zero _,equation X h.1,fun j hj hj' => hs j ⟨hj,hj'⟩⟩

def ideal (K : Type) [Field K] (n : ℕ) : Ideal (Poly n K) :=
  Ideal.span (glSquareZeroRel K n ∪ {x | ∃ j, Pf.Wanted n j ∧ x = glCharCoeff K n j})

omit [CharP R 2] in
theorem eval_ideal (φ : Poly n K →+* R) :
    ideal K n ≤ RingHom.ker φ ↔ Equations ((glGenMatrix K n).map φ) := by
  have h (i j : Fin n) :
      φ (((glGenMatrix K n)^2) i j) =
        ((glGenMatrix K n).map φ * (glGenMatrix K n).map φ) i j := by
    rw [sq,← Matrix.map_mul]; rfl
  have hc (j : ℕ) : φ (glCharCoeff K n j) =
      ((glGenMatrix K n).map φ).charpoly.coeff (n-j) := by
    rw [Matrix.charpoly_map,Polynomial.coeff_map]; rfl
  rw [ideal,Ideal.span_le]
  constructor
  · intro ht
    refine ⟨Matrix.ext fun i j => ?_,fun j hj => ?_⟩
    · rw [← h]
      exact ht (.inl ⟨i,j,rfl⟩)
    rw [← hc]
    exact ht (.inr ⟨j,hj,rfl⟩)
  rintro ⟨h₁,h₂⟩ _ (⟨i,j,rfl⟩|⟨j,hj,rfl⟩)
  · exact (h i j).trans (congrArg (fun M => M i j) h₁)
  exact (hc j).trans (h₂ j hj)

end
end PhaseTwo.ManuscriptLate.LinearCone
