import PhaseTwo.SquarePairRoots
import CharTwo.Fields

/-! # The initial extension containing square roots of a specified set -/
namespace PhaseTwo.SquareField
noncomputable section
open CharTwo CharTwo.Extension.TangentAndRees
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K : Type} [Field K] [CharP K 2]

def HasRoots (S : Set K) (L : Type) [Field L] [Algebra K L] : Prop :=
  ∀ a ∈ S, ∃ r : L, r^2 = algebraMap K L a

def root (c : K) : AlgebraicClosure K :=
  (PerfectRing.bijective_frobenius (R := AlgebraicClosure K) (p := 2)).surjective
    (algebraMap K (AlgebraicClosure K) c) |>.choose

theorem root_sq (c : K) : root c ^ 2 = algebraMap K (AlgebraicClosure K) c :=
  ((PerfectRing.bijective_frobenius (R := AlgebraicClosure K) (p := 2)).surjective
    (algebraMap K (AlgebraicClosure K) c)).choose_spec

def generated (S : Set K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (root '' S)

theorem finite {S : Set K} (h : S.Finite) : FiniteDimensional K (generated S) := by
  let := (h.image root).to_subtype
  exact IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)

theorem contains (S : Set K) : HasRoots S (generated S) := by
  intro a ha
  refine ⟨⟨root a,IntermediateField.subset_adjoin K _ ⟨a,ha,rfl⟩⟩,Subtype.ext ?_⟩
  exact root_sq a

variable (L : Type) [Field L] [Algebra K L]

/-- Elements with square in K for which the same square is realized in L. -/
def comparable (K : Type) [Field K] [CharP K 2] (L : Type) [Field L] [Algebra K L] :
    IntermediateField K (AlgebraicClosure K) where
  carrier := {x | ∃ c : K, x^2 = algebraMap K (AlgebraicClosure K) c ∧ ∃ y : L, y^2 = algebraMap K L c}
  zero_mem' := ⟨0,by simp,0,by simp⟩
  one_mem' := ⟨1,by simp,1,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha,u,hu⟩ ⟨b,hb,v,hv⟩
    exact ⟨a*b,by rw [mul_pow,ha,hb,map_mul],u*v,by rw [mul_pow,hu,hv,map_mul]⟩
  add_mem' := by
    rintro x y ⟨a,ha,u,hu⟩ ⟨b,hb,v,hv⟩
    exact ⟨a+b,by rw [AffineGroup.add_sq K,ha,hb,map_add],
      u+v,by rw [AffineGroup.add_sq K,hu,hv,map_add]⟩
  inv_mem' := by
    rintro x ⟨a,ha,u,hu⟩
    exact ⟨a⁻¹,by rw [inv_pow,ha,map_inv₀],u⁻¹,by rw [inv_pow,hu,map_inv₀]⟩
  algebraMap_mem' c := ⟨c^2,(map_pow _ c 2).symm,algebraMap K L c,(map_pow _ c 2).symm⟩

theorem below {S : Set K} (h : HasRoots S L) : generated S ≤ comparable K L := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨c,hc,rfl⟩
  exact ⟨c,root_sq _,h c hc⟩

end
end PhaseTwo.SquareField
