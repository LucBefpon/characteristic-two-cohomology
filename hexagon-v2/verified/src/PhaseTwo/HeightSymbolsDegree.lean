import PhaseTwo.HeightSymbols
import PhaseTwo.HeightSplittingField
import PhaseTwo.ABDimensionForms

/-! # Simultaneous height and cohomological degrees of an associated graded algebra -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}
open ABReview
variable (red : G.Reductive)

def Hdegree (q : ℕ) := symbols (H red) (G.FirstExtq q)
def Tdegree (q : ℕ) := symbols (T red) (tatePiece red q)
def Bdegree (q : ℕ) := symbols (BarH red) (G.Hq q)

theorem splitGr_degree (q : ℕ) (z : (H red).Gr) :
    splitGr red z ∈ Tdegree red q ↔ z ∈ Hdegree red q := by
  apply symbols_equiv (forward red) (backward red)
  intro x
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  exact (splitting red).injective h ▸ hy

theorem barGr_degree (q : ℕ) (z : (BarH red).Gr) :
    barGr red z ∈ Hdegree red q ↔ z ∈ Bdegree red q :=
  symbols_equiv (bar_forward red) (bar_backward red) (G.barExt_mem_iff q) z

variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem Hdegree_base (q : ℕ) :
    extendSpace (H_base red L).extends_theta (Hdegree red q) =
      Hdegree (red.extendField L) q :=
  symbols_base (H_base red L) (G.extendExt_degree L q)

theorem Bdegree_base (q : ℕ) :
    extendSpace (BarH_base red L).extends_theta (Bdegree red q) =
      Bdegree (red.extendField L) q :=
  symbols_base (BarH_base red L) (G.extendBarH_degree L q)

theorem Tdegree_base (q : ℕ) :
    extendSpace (T_base red L).extends_theta (Tdegree red q) =
      Tdegree (red.extendField L) q := by
  apply symbols_base
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(show G.scalarExt L x ∈ (G.extendField L).FirstExtq q by
      have h : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
          (G.extendField L).FirstExtq q := G.extendExt_degree L q
      rw [← h,mem_ground_extend]
      exact hx),splitting_scalar red L x⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (mem_extendSpace _ _ _).mpr
  intro p
  have h : extendSpace (G.scalarExt_extends L) (G.FirstExtq q) =
      (G.extendField L).FirstExtq q := G.extendExt_degree L q
  rw [← h] at hx
  exact ⟨_,(mem_extendSpace _ _ _).mp hx p,
    ((G.scalarExt_extends L).part_natural (G.scalarT_extends L)
      (splitting red).toAlgHom (splitting (red.extendField L)).toAlgHom
      (splitting_scalar red L) p x).symm⟩

end
end PhaseTwo.CohomologyHeight
