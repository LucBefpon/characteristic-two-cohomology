import SpinSchemeRank
import SpinCliffordSmall

/-!
# Clifford Spin, the split special orthogonal target, and the pullback in Corollary 12.4
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open OrbitOpen (Cartesian Fppf)
open DerivedCover
open BaseChange (along)
attribute [local instance] special_finite Sp.finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

open CharTwo.DegreeTable CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptLate.Small (cover₃ cover₄ cover₅)
open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (symplectic_source product_source)
variable {F : G.Flag} {d : F.Data}

/-- Uniform for every vector choice, in particular for the chosen D₄ node. -/
theorem complete_vector (M : Orthogonal.Vector d n alt) :
    Matched M.red M.family (vectorAxis M) := by
  obtain ⟨hs,hc⟩ := Perpendicular.simply M.red M.c.coords
  obtain ⟨e⟩ := vector_clifford M
  exact matched (split_vector M) hs hc e (fun _ => vector_rank M)

theorem complete_B (hs : Semisimple G) (hc : SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeB n)) :
    Nonempty (Orthogonal.Vector d n false) ∧
      ∀ M : Orthogonal.Vector d n false, Matched hs.reductive M.family (vectorAxis M) :=
  ⟨Orthogonal.vectors_B hs hc hn ht,complete_vector⟩

theorem complete_D (hs : Semisimple G) (hc : SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeD n hn)) :
    Nonempty (Orthogonal.Vector d n true) ∧
      ∀ M : Orthogonal.Vector d n true, Matched hs.reductive M.family (vectorAxis M) :=
  ⟨Orthogonal.vectors_D hs hc hn ht,complete_vector⟩

variable (K)

theorem complete_three : Matched (Sp.reductive K 1) (cover₃ K) (axis_three K) := by
  obtain ⟨hs,hc⟩ := symplectic_source K 1
  obtain ⟨e⟩ := three_clifford K
  apply matched (split_three K) hs hc e
  intro r hr hu _
  rw [le_antisymm hu hr]
  exact rank_three K

theorem complete_four : Matched (redFour K) (cover₄ K) (axis_four K) := by
  obtain ⟨hs,hc⟩ := product_source K
  obtain ⟨e⟩ := four_clifford K
  apply matched (split_four K) hs hc e
  intro r hr hu he
  obtain ⟨k,hk⟩ := he rfl
  rw [show r = 2 by omega]
  exact rank_four K

theorem complete_five : Matched (Sp.reductive K 2) (cover₅ K) (axis_five K) := by
  obtain ⟨hs,hc⟩ := symplectic_source K 2
  obtain ⟨e⟩ := five_clifford K
  exact matched (split_five K) hs hc e (fun _ hl hu _ => rank_five K hl hu)

#print axioms complete_vector
#print axioms complete_B
#print axioms complete_D
#print axioms complete_three
#print axioms complete_four
#print axioms complete_five

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
