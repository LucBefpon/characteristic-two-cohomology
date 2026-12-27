import PhaseTwo.SpanAxisParity

/-! # Combining independent component corrections -/

namespace PhaseTwo.Span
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
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W} {n : G.Point K} {v : G.lie}

theorem Block.component_eq (B : Block d W) (ha : a ∈ d.roots) :
    d.component d.roots a = d.component d.roots B.z ↔ B.inside a := by
  constructor
  · intro he
    exact .inl (he ▸ d.component_self ha)
  rintro (h|h)
  · have hl := mem_component.mp h
    ext b
    rw [mem_component,mem_component]
    exact ⟨hl.trans, (hl.symm B.rank.1.subsystem).trans⟩
  exact (B.sign.asymmetric ha (d.component_subset _ _ h)).elim

def CorrectedSet (d : F.Data) (n : G.Point K) (v : G.lie) (lam : F.P)
    (S : Finset (Finset F.P)) : Prop :=
  ∃ u t, F.T.dChar u v = 0 ∧ Recorded d n v t ∧
    ∀ a ∈ d.roots,
      (d.component d.roots a ∈ S → 4 ∣
        (2*Lattice.pair lam (d.coroot a) - Lattice.pair (u+u+t) (d.coroot a))) ∧
      (d.component d.roots a ∉ S → Lattice.pair (u+u+t) (d.coroot a) = 0)

omit [Algebra.FiniteType K A] in
theorem CorrectedSet.union_all {S : Finset (Finset F.P)} (ht : v ∈ subgroupLie F.T.τ.range)
    (h : ∀ C ∈ S, CorrectedSet d n v lam {C}) : CorrectedSet d n v lam S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,0,F.T.dChar_zero ht,Recorded.zero d n ht,fun a _ => ?_⟩
    simp [zero_pair]
  | @insert C S hC ih =>
    obtain ⟨u,t,hu,hrt,hr⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨u',t',hu',hrt',hr'⟩ := h C (Finset.mem_insert_self _ _)
    refine ⟨u+u',t+t',by rw [F.T.dChar_add ht,hu,hu',add_zero],
      Recorded.add ht hrt hrt',fun a ha => ?_⟩
    rw [show u+u'+(u+u')+(t+t') = u+u+t+(u'+u'+t') by abel,add_pair]
    have h₁ := hr a ha
    have h₂ := hr' a ha
    simp only [Finset.mem_singleton] at h₂
    constructor
    · intro hi
      rcases Finset.mem_insert.mp hi with he|he
      · rw [h₁.2 (by rw [he]; exact hC),zero_add]
        exact h₂.1 he
      rw [h₂.2 (fun e => hC (e ▸ he)),add_zero]
      exact h₁.1 he
    intro hi
    rw [h₁.2 (fun e => hi (Finset.mem_insert_of_mem e)),
      h₂.2 (fun e => hi (Finset.mem_insert.mpr (.inl e))),add_zero]

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)}

include P in
theorem AtVertex.singleton (hv : AtVertex red x v F) (h : Compatible d (orbitSpan x.val) lam)
    (hz : ¬ Even (Lattice.pair lam (d.coroot C.z))) :
    CorrectedSet d (expPoint red x).val v lam {d.component d.roots C.z} := by
  suffices ∃ u t, F.T.dChar u v = 0 ∧ Recorded d (expPoint red x).val v t ∧
      Corrects C lam (u+u+t) by
    obtain ⟨u,t,hu,ht,h₁,h₂⟩ := this
    refine ⟨u,t,hu,ht,fun a ha => ?_⟩
    rw [Finset.mem_singleton,C.component_eq ha]
    exact ⟨h₁ a ha,h₂ a ha⟩
  by_cases hf : C.flat
  · exact ⟨0,C.mark,F.T.dChar_zero hv.toral,AtVertex.record P hv hf,
      by rw [zero_add,zero_add]; exact Block.mark_corrects h hf hz⟩
  obtain ⟨T⟩ := exists_axes C
  exact ⟨T.projection lam,0,AtVertex.projection P hv T hf h,Recorded.zero d _ hv.toral,
    by rw [add_zero]; exact T.projection_corrects hf h⟩

end
end PhaseTwo.Span
