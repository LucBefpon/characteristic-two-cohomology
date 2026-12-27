import PhaseTwo.ACDiagram

/-!
# Constructing the Cartan blocks

Every nonempty induced subdiagram has an endpoint, since a diagram of
constant row sum two would have singular Cartan matrix. Remove that
endpoint and continue from its neighbor, which is now an endpoint.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


omit [CharP K 2] [Algebra.FiniteType K A]

variable {S : Finset (Node d)} {i j : Node d} {l : List (Node d)}

theorem low_unique (hs : d.RootSupport) (hl : ∑ k ∈ S, off d i k ≤ 1)
    (hj : j ∈ S) (he : 0 < off d i j) :
    off d i j = 1 ∧ ∀ k ∈ S, k ≠ j → off d i k = 0 := by
  have hz := Finset.sum_erase_add S (off d i) hj
  have hp := Finset.sum_nonneg (s := S.erase j) (f := off d i)
    (fun k _ => off_nonneg hs i k)
  refine ⟨by omega,?_⟩
  intro k hk hne
  have hh := Finset.single_le_sum (f := off d i) (fun k _ => off_nonneg hs i k)
    (Finset.mem_erase.mpr ⟨hne,hk⟩)
  have := off_nonneg hs i k
  omega

theorem next_low (hs : d.RootSupport) (h : RowBound d) (hi : i ∈ S)
    (he : 0 < off d i j) : ∑ k ∈ S.erase i, off d j k ≤ 1 := by
  have hz := Finset.sum_erase_add S (off d j) hi
  have hp := (off_pos hs).mp he
  have hh := deficit_nonneg hs h S j
  unfold deficit at hh
  omega

theorem prepend_chain (hs : d.RootSupport) (h : RowBound d)
    (hij : off d i j = 1) (hn : i ∉ j::l)
    (hf : ∀ k ∈ l, off d i k = 0)
    (ht : CartanChain d 1 (j::l) ∨ CartanChain d 2 (j::l)) :
    CartanChain d 1 (i::j::l) ∨ CartanChain d 2 (i::j::l) := by
  have hji := (off_pos hs).mp (show 0 < off d i j by omega)
  cases l with
  | nil =>
    have := entry_bound hs h j i
    by_cases he : off d j i = 1
    · exact Or.inl (.two hij he)
    exact Or.inr (.two hij (by omega))
  | cons k l =>
    have hjk : off d j k = 1 := ht.elim (fun h => h.first) (fun h => h.first)
    have hki : k ≠ i := by
      rintro rfl
      exact hn (by simp)
    have hz := Finset.sum_erase_add Finset.univ (off d j) (Finset.mem_univ i)
    have hl := Finset.single_le_sum (f := off d j) (fun z _ => off_nonneg hs j z)
      (Finset.mem_erase.mpr ⟨hki,Finset.mem_univ k⟩)
    have := h j
    have he : off d j i = 1 := by omega
    exact ht.imp (fun h => .cons hij he hf h) (fun h => .cons hij he hf h)

def IsBlock (d : F.Data) (S : Finset (Node d)) (l : List (Node d)) : Prop :=
  l.Nodup ∧ l.toFinset ⊆ S ∧ ClosedIn d S l.toFinset ∧ (CartanChain d 1 l ∨ CartanChain d 2 l)

theorem block_from (hs : d.RootSupport) (h : RowBound d) (hi : i ∈ S)
    (hl : ∑ j ∈ S, off d i j ≤ 1) : ∃ l, IsBlock d S (i::l) := by
  induction S using Finset.strongInductionOn generalizing i
  · rename_i S ih
    by_cases he : ∃ j ∈ S, 0 < off d i j
    · obtain ⟨j,hj,hij⟩ := he
      have hne : j ≠ i := by
        rintro rfl
        rw [off_diag] at hij
        omega
      obtain ⟨he,hf⟩ := low_unique hs hl hj hij
      obtain ⟨l,hn,ht,hc,hr⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
        (Finset.mem_erase.mpr ⟨hne,hj⟩) (next_low hs h hi hij)
      have hni : i ∉ j::l := fun hm => (Finset.notMem_erase _ _) (ht (List.mem_toFinset.mpr hm))
      refine ⟨j::l,List.nodup_cons.mpr ⟨hni,hn⟩,?_,?_,?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset hi (ht.trans (Finset.erase_subset _ _))
      · rw [List.toFinset_cons]
        intro x hx y hy hp
        rcases Finset.mem_insert.mp hx with rfl|hx
        · have hyj : y = j := by
            by_contra hh
            exact hp.ne' (hf y hy hh)
          subst y
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)
        by_cases hye : y = i
        · exact Finset.mem_insert.mpr (.inl hye)
        exact Finset.mem_insert_of_mem (hc x hx y (Finset.mem_erase.mpr ⟨hye,hy⟩) hp)
      · apply prepend_chain hs h he hni _ hr
        intro k hk
        have hk' := ht (List.mem_toFinset.mpr (List.mem_cons_of_mem j hk))
        exact hf k (Finset.erase_subset _ _ hk') (fun he => (List.nodup_cons.mp hn).1 (he ▸ hk))
    refine ⟨[],by simp,by simpa using hi,?_,Or.inl (.one i)⟩
    intro x hx y hy hp
    have hxi : x = i := by simpa using hx
    subst x
    exact (he ⟨y,hy,hp⟩).elim

theorem block_cover (hs : d.RootSupport) (h : RowBound d) (hi : i ∈ S) :
    ∃ l, i ∈ l ∧ IsBlock d S l := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    obtain ⟨j,hj,hl⟩ := low_vertex hs h S ⟨i,hi⟩
    obtain ⟨l,hn,ht,hc,hr⟩ := block_from hs h hj hl
    by_cases he : i ∈ j::l
    · exact ⟨j::l,he,hn,ht,hc,hr⟩
    let T := (j::l).toFinset
    have hsub : S \ T ⊂ S := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro h
      exact (Finset.mem_sdiff.mp (h hj)).2 (List.mem_toFinset.mpr List.mem_cons_self)
    obtain ⟨m,hm,hmn,hmt,hmc,hmr⟩ := ih _ hsub (Finset.mem_sdiff.mpr
      ⟨hi,fun ht => he (List.mem_toFinset.mp ht)⟩)
    refine ⟨m,hm,hmn,hmt.trans Finset.sdiff_subset,?_,hmr⟩
    intro x hx y hy hp
    obtain ⟨hxS,hxT⟩ := Finset.mem_sdiff.mp (hmt hx)
    have hyT : y ∉ T := fun hyt => hxT (hc y hyt x hxS ((off_pos hs).mp hp))
    exact hmc x hx y (Finset.mem_sdiff.mpr ⟨hy,hyT⟩) hp

theorem rowBound_iff_typeAC (hs : d.RootSupport) : RowBound d ↔ TypeAC d := by
  refine ⟨fun h i => ?_,fun h => h.rowBound hs⟩
  obtain ⟨l,hi,hn,_,hc,hr⟩ := block_cover hs h (Finset.mem_univ i)
  exact ⟨l,hi,hn,hc,hr⟩

end
end CharTwo.PhaseTwo.AC
