import PhaseTwo.ManuscriptSquaresRank

/-!
# The diagram forced by a vanishing defect
-/
namespace PhaseTwo.ManuscriptSquares.Simple
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction CharTwo.PhaseTwo.AC
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.DegreeTable
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Trace
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : ℕ}

/-- Irreducibility of a nonempty Dynkin diagram. -/
def IrreducibleDiagram (d : F.Data) : Prop :=
  Nonempty (Node d) ∧ ∀ S : Finset (Node d), S.Nonempty →
    ClosedIn d Finset.univ S → S = Finset.univ

def adjacent (i j : ℕ) : ℤ := if i+1 = j ∨ j+1 = i then 1 else 0

theorem entries [IsAlgClosed K] {l : List (Node d)} (hc : CartanChain d 1 l) :
    ∀ i j, off d (l.get i) (l.get j) = adjacent i.val j.val := by
  induction hc with
  | one a =>
    intro i j
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    rw [show i = j by exact Fin.ext (hi.trans hj.symm),off_diag,hj]
    rfl
  | @two a b h h' =>
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact off_diag _ | exact h | exact h'
  | @cons a b c l h h' hf ht ih =>
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact off_diag _
      refine Fin.cases ?_ (fun j => ?_) j
      · exact h
      have hz := hf ((c::l).get j) (List.get_mem _ _)
      simpa [adjacent] using hz
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact h'
      have hz := (off_zero _ _).mp (hf ((c::l).get i) (List.get_mem _ _))
      simpa [adjacent] using hz
    simpa [adjacent] using ih i j


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem diagram (red : G.Reductive) (h : IrreducibleDiagram d) (hf : d.f = 0) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (HasType d (typeA n)) := by
  obtain ⟨hs,hd,e,⟨w⟩⟩ := reductive_root_hypotheses d red
  have hr := defect_zero_rootType red hf
  have hb := ((independent_iff_rowBound_saturated hs hd e w).mp hr.coroot_indep).1
  obtain ⟨i⟩ := h.1
  obtain ⟨l,hi,hn,hc,hchain⟩ := (rowBound_iff_typeAC hs).mp hb i
  have eq := h.2 l.toFinset ⟨i,List.mem_toFinset.mpr hi⟩ hc
  have ho := entries (single_chain (single_edges hs hd e w hf hb hr) hchain)
  have hb' : Function.Bijective l.get := by
    refine ⟨List.nodup_iff_injective_get.mp hn,fun j => ?_⟩
    exact List.mem_iff_get.mp (List.mem_toFinset.mp (eq ▸ Finset.mem_univ j))
  refine ⟨l.length,List.length_pos_of_mem hi,⟨Equiv.ofBijective l.get hb',?_⟩⟩
  intro i j
  change cartan d (l.get i) (l.get j) = cartanA l.length i j
  rw [off_entry,ho]
  simp only [hn.get_inj_iff,cartanA,adjacent,Fin.ext_iff]
  split_ifs <;> omega

end
end PhaseTwo.ManuscriptSquares.Simple
