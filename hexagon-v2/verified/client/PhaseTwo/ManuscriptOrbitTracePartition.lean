import PhaseTwo.ManuscriptOrbitTraceChain
import PhaseTwo.ManuscriptOrbitTracePath

/-!
# A family of reflection-stable weight sets

Choose one chain at a time. Each simple coroot tests nontrivially on
exactly one of the sets, and on exactly two weights in that set.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Trace

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Algebra.FiniteType K A] [CharP K 2]

def ZeroAt (S : Finset F.P) (i : Node d) : Prop := ∀ b ∈ S, test b i = 0

def Block (m : ℤ) (I : Finset (Node d)) (S : Finset F.P) : Prop :=
  (∀ i ∈ I, Edge m S i) ∧ (∀ i ∉ I, ZeroAt S i)

def Family (m : ℤ) (I : Finset (Node d)) (T : Finset (Finset F.P)) : Prop :=
  (∀ i ∈ I, ∃ S ∈ T, Edge m S i ∧ ∀ R ∈ T, R ≠ S → ZeroAt R i) ∧
    (∀ i ∉ I, ∀ S ∈ T, ZeroAt S i)

abbrev sizeOfStep (μ : OddWeights d) : ℤ := ↑(2*μ.r+1 : ℕ)

variable {I J : Finset (Node d)} {S : Finset F.P} {T : Finset (Finset F.P)} {m : ℤ}

theorem block (hs : d.RootSupport) (μ : OddWeights d) {i : Node d} {l : List (Node d)}
    (hn : (i::l).Nodup) (hc : ClosedIn d Finset.univ (i::l).toFinset)
    (ht : CartanChain d 1 (i::l)) :
    ∃ S, Block (sizeOfStep μ) (i::l).toFinset S := by
  have hm : 0 < sizeOfStep μ := by unfold sizeOfStep; positivity
  have hv : test (μ.weight i) i = sizeOfStep μ := by rw [test,μ.pair,ite_eq_left rfl]
  have hu (j : Node d) (h : i ≠ j) : test (μ.weight i) j = 0 := by rw [test,μ.pair,ite_eq_right h]
  obtain ⟨S,hS⟩ := construct hm ht hn (μ.weight i) hv
    (fun j hj => hu j (fun h => (List.nodup_cons.mp hn).1 (h.symm ▸ hj)))
  refine ⟨S,fun j hj => hS.edges _ (List.mem_toFinset.mp hj),?_⟩
  intro j hj b hb
  have hzero (k : Node d) (hk : k ∈ i::l) : cartan d k j = 0 := by
    have hne : k ≠ j := fun h => hj (List.mem_toFinset.mpr (h ▸ hk))
    have he := le_antisymm (le_of_not_gt (fun hp =>
      hj (hc k (List.mem_toFinset.mpr hk) j (Finset.mem_univ _) hp))) (off_nonneg hs k j)
    rw [off_entry,ite_eq_right hne,he,sub_zero]
  have hv' := hu j (by rintro rfl; exact hj (List.mem_toFinset.mpr List.mem_cons_self))
  by_cases he : b = μ.weight i
  · rw [he,hv']
  rw [hS.rest j (fun k hk => hzero k (List.mem_cons_of_mem _ hk)) b hb he,
    step_pair,hzero i List.mem_cons_self,hv',mul_zero,sub_zero]

omit [IsAlgClosed K] in
theorem join (hsub : J ⊆ I) (h : Block m J S) (h' : Family m (I \ J) T) :
    Family m I (insert S T) := by
  constructor
  · intro i hi
    by_cases hij : i ∈ J
    · refine ⟨S,Finset.mem_insert_self _ _,h.1 i hij,fun R hR hn => ?_⟩
      exact h'.2 i (fun he => (Finset.mem_sdiff.mp he).2 hij) R
        ((Finset.mem_insert.mp hR).resolve_left hn)
    obtain ⟨R,hR,h₁,h₂⟩ := h'.1 i (Finset.mem_sdiff.mpr ⟨hi,hij⟩)
    refine ⟨R,Finset.mem_insert_of_mem hR,h₁,?_⟩
    intro U hU hn
    rcases Finset.mem_insert.mp hU with rfl|hU
    · exact h.2 i hij
    exact h₂ U hU hn
  intro i hi R hR
  rcases Finset.mem_insert.mp hR with rfl|hR
  · exact h.2 i (fun hj => hi (hsub hj))
  exact h'.2 i (fun he => hi (Finset.mem_sdiff.mp he).1) R hR

theorem family (hs : d.RootSupport) (μ : OddWeights d) (hrow : RowBound d)
    (he : ∀ i j, off d i j ≠ 2)
    (I : Finset (Node d)) (hc : ClosedIn d Finset.univ I) :
    ∃ T, Family (sizeOfStep μ) I T := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨j,hj,hl⟩ := low_vertex hs hrow I hn
      obtain ⟨l,hnd,ht,hb,hchain⟩ := block_from hs hrow hj hl
      let J := (j::l).toFinset
      have hJ : ClosedIn d Finset.univ J :=
        fun a ha b hb' hp => hb a ha b (hc a (ht ha) b hb' hp) hp
      have hd : I \ J ⊂ I := by
        refine ⟨Finset.sdiff_subset,fun h => ?_⟩
        exact (Finset.mem_sdiff.mp (h hj)).2 (List.mem_toFinset.mpr List.mem_cons_self)
      have hk : ClosedIn d Finset.univ (I \ J) := by
        intro a ha b hb' hp
        obtain ⟨hai,haj⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hc _ hai _ hb' hp,fun hj' =>
          haj (hJ _ hj' _ (Finset.mem_univ _) ((off_pos hs).mp hp))⟩
      obtain ⟨T,hT⟩ := ih _ hd hk
      obtain ⟨S,hS⟩ := block hs μ hnd hJ (single_chain he hchain)
      exact ⟨insert S T,join ht hS hT⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp [Family]⟩

end PhaseTwo.ManuscriptOrbit.Trace
