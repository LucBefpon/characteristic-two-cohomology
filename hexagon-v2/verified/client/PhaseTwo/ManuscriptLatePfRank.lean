import PhaseTwo.ManuscriptLatePfOrdered

/-! # Proposition 12.1, the quotient ideals for rank bounds and the alternating locus -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {alt : Bool} [CharP K 2] [CharP R 2]

theorem extended_map [CharP S 2] (h : Alternating P) (v : Letter n → R)
    (φ : R →+* S) (I : Col n) :
    φ ((extended P v).atSet I) =
      (extended (P.map φ) (fun i => φ (v i))).atSet I := by
  simp only [extended,plus,laplace,map_add,map_sum,map_mul,vector_map h]

theorem presentation_test (φ : Polys K n →+* R) :
    presentation K n ≤ RingHom.ker φ ↔
      MatrixRelations ((spGenP K n).map φ) (fun i => φ (spGenV K n i)) := by
  rw [presentation,Ideal.span_union,sup_le_iff,matrix_test,scalar_test _ _ (fun _ h => h.2)]
  exact ⟨fun h => ⟨(generic K n).map φ,h.1.1,h.1.2,fun j hl hu => h.2 j ⟨hl,hu⟩⟩,
    fun h => ⟨⟨h.vec,h.mat⟩,fun j hj => h.scalar j hj.1 hj.2⟩⟩

def rankIdeal (K : Type) [Field K] (n r : ℕ) (alt : Bool) : Ideal (Polys K n) :=
  presentation K n ⊔
    Ideal.span {x | ∃ I : Col n, r < I.card ∧ x = (extended (spGenP K n) (spGenV K n)).atSet I} ⊔
    Ideal.span {x | alt = true ∧ ∃ i, x = spGenV K n i}

abbrev RankRing (K : Type) [Field K] (n r : ℕ) (alt : Bool) :=
  Polys K n ⧸ rankIdeal K n r alt

theorem rank_test (φ : Polys K n →+* R) :
    rankIdeal K n r alt ≤ RingHom.ker φ ↔
      Cuts r alt ((spGenP K n).map φ) (fun i => φ (spGenV K n i)) := by
  rw [rankIdeal,sup_le_iff,sup_le_iff,presentation_test,Ideal.span_le,Ideal.span_le]
  constructor
  · rintro ⟨⟨h,hr⟩,hv⟩
    refine ⟨h,?_,?_⟩
    · intro I hi
      rw [← extended_map (generic K n)]
      exact hr ⟨I,hi,rfl⟩
    intro ha
    funext i
    exact hv ⟨ha,i,rfl⟩
  intro h
  refine ⟨⟨h.toMatrixRelations,?_⟩,?_⟩
  · rintro _ ⟨I,hi,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,extended_map (generic K n),h.rank I hi]
  rintro _ ⟨ha,i,rfl⟩
  exact congrFun (h.alternating ha) i

theorem full_rank (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    rankIdeal K n n false = presentation K n := by
  apply universal
  intro S _ _ _
  let := charP_of_injective_algebraMap (algebraMap K S).injective 2
  intro φ
  rw [rank_test,presentation_test]
  exact ⟨Cuts.toMatrixRelations,MatrixRelations.full⟩

theorem eval_test [Algebra K R] (h : Alternating P) (v : Letter n → R) :
    rankIdeal K n r alt ≤ RingHom.ker (evaluation K P v).toRingHom ↔ Cuts r alt P v := by
  rw [rank_test]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eval_p h,eval_v]

abbrev Tableau (n r : ℕ) (alt : Bool) := {L : Text n // Standard r alt L}

def productAt (P : Mat n R) (v : Letter n → R) (T : Tableau n r alt) : R :=
  valAt P v T.val

theorem val_map [CharP S 2] (h : Alternating P) (v : Letter n → R) (φ : R →+* S) (L : Text n) :
    φ (valAt P v L) = valAt (P.map φ) (fun i => φ (v i)) L := by
  induction L with
  | nil => simp [valAt]
  | cons I L ih => rw [val_cons,map_mul,extended_map h,ih,val_cons]

end
end PhaseTwo.ManuscriptLate.Pf
