import PhaseTwo.ManuscriptEarlyKoszulFamily

/-! # Generation of the extended ring by its coordinate spaces -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]

open CharTwo

def place : Option I → Label I
  | none => (0,1)
  | some i => (atom i,0)

omit [Fintype I] in
theorem place_nonneg (i : Option I) : 0 ≤ (place i).1 := by
  cases i
  · exact le_rfl
  · exact atom_nonneg _

def count (z : Label I) := (size z.1).toNat + z.2

theorem place_decompose (z : Label I) (hz : 0 ≤ z.1) (hn : z ≠ 0) :
    ∃ (i : Option I) (w : Label I), z = place i+w ∧ 0 ≤ w.1 ∧ count w < count z := by
  obtain ⟨a,t⟩ := z
  change 0 ≤ a at hz
  cases t with
  | zero =>
    have ha : a ≠ 0 := by rintro rfl;exact hn rfl
    obtain ⟨i,hi⟩ := decompose_degree hz ha
    refine ⟨some i,(a-atom i,0),?_,sub_nonneg.mpr hi,?_⟩
    · simp [place]
    simp only [count,map_sub,size_atom]
    have h := size_mono hi
    rw [size_atom] at h
    omega
  | succ t =>
    refine ⟨none,(a,t),?_,hz,?_⟩
    · simp [place,add_comm]
    simp [count]

variable (E : IndexedAlgebra K A (Label I))

omit [Fintype I] in
theorem piece_closed (U : Subalgebra K E.sums) (z w : Label I)
    (hz : ∀ x, E.incl z x ∈ U) (hw : ∀ x, E.incl w x ∈ U)
    (h : E.space (z+w) = E.space z * E.space w) (x : E.space (z+w)) :
    E.incl (z+w) x ∈ U := by
  let P (u : A) := ∃ hu : u ∈ E.space (z+w), E.incl (z+w) ⟨u,hu⟩ ∈ U
  have hs : x.val ∈ E.space z * E.space w := h ▸ x.property
  suffices P x.val from this.choose_spec
  refine Submodule.mul_induction_on hs ?_ ?_
  · intro u hu v hv
    refine ⟨E.mul hu hv,?_⟩
    have hm := U.mul_mem (hz ⟨u,hu⟩) (hw ⟨v,hv⟩)
    rwa [E.incl_mul] at hm
  · rintro u v ⟨hu,h⟩ ⟨hv,h'⟩
    refine ⟨Submodule.add_mem _ hu hv,?_⟩
    have ht := U.add_mem h h'
    rwa [← map_add] at ht

end
end PhaseTwo.Manuscript.Koszul
