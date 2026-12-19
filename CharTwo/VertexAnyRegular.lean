import CharTwo.VertexRefinement
import CharTwo.VertexArtinian

/-!
# Čech vanishing from arbitrary quadratic regular parameters

The parameters need not be a subset of the cover. Adjoin them as
redundant coordinates, extend the given cocycle, and then solve using
their regularity and the upper bound for the parameter quotient.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular
set_option autoImplicit false

variable {σ η ι R K : Type} [CommRing R] {r : ι → R} {v : η → R}
  {u : σ → R} {H : ℤ → R → Prop}

namespace Regular

theorem generated_map (e : σ ↪ η) (he : ∀ i, v (e i) = u i) (T : Finset σ) :
    generated v (T.map e) = generated u T := by
  rw [generated,Finset.coe_map,← Set.image_comp,show v ∘ e = u from funext he]

variable [Fintype σ] [Fintype η]

theorem generated_equiv (e : σ ≃ η) (he : ∀ i, v (e i) = u i) :
    generated v Finset.univ = generated u Finset.univ := by
  rw [← Finset.map_univ_equiv e]
  exact generated_map e.toEmbedding he _

theorem Chain.equiv [DecidableEq σ] [DecidableEq η] (e : σ ≃ η) (he : ∀ i, v (e i) = u i)
    {T : Finset σ} (h : Chain u T) : Chain v (T.map e.toEmbedding) := by
  induction h with
  | done => rw [Finset.map_univ_equiv];exact Chain.done
  | @step T i hi hc _ ih =>
    rw [Finset.map_insert] at ih
    refine Chain.step (e i) ?_ ?_ ih
    · intro hm
      obtain ⟨j,hj,heq⟩ := Finset.mem_map.mp hm
      exact hi (e.injective heq ▸ hj)
    intro x
    rw [generated_map e.toEmbedding he,he]
    exact hc x

theorem TopBound.equiv (e : σ ≃ η) (he : ∀ i, v (e i) = u i)
    (h : TopBound u H) : TopBound v H := by
  rw [TopBound,generated_equiv e he,← Fintype.card_congr e]
  exact h

omit [Fintype η] in
/-- The index type of a subset selected by a finite embedding. -/
def imageEquiv (e : σ ↪ η) : σ ≃ ↥(Finset.univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨i,rfl⟩⟩

variable [Field K] [Algebra K R] [DecidableEq σ] [DecidableEq η]

omit [Fintype η] in
theorem parameters_on_image (G : Grading (algebraMap K R) H) (hv : ∀ i, H 2 (v i))
    (e : σ ↪ η) (he : ∀ i, v (e i) = u i)
    [Module.Finite K (R ⧸ generated u Finset.univ)]
    (hr : Chain u ∅) (ht : TopBound u H) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Stage.Parameters K B v H (Finset.univ.map e)) := by
  let J := Finset.univ.map e
  let t : ↥J → R := fun i => v i.val
  have hh : ∀ i, t (imageEquiv e i) = u i := he
  let : Module.Finite K (R ⧸ generated t Finset.univ) := by
    rw [generated_equiv (imageEquiv e) hh]
    infer_instance
  have hr' : Chain t ∅ := by
    simpa only [Finset.map_empty] using hr.equiv (imageEquiv e) hh
  obtain ⟨B,hB,⟨A⟩⟩ := residue_basis G (ht.equiv (imageEquiv e) hh)
  exact ⟨B,hB,⟨parameters v J G (fun i => hv i.val) hr' A⟩⟩

end Regular

namespace Stage

open Cover

variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    [Field K] [CharP K 2] [Algebra K R] {p : ℕ} {q : ℤ}

theorem primitive_of_regular (G : Grading (algebraMap K R) H) (h : DegreeRules r H)
    (hu : ∀ i, H 2 (u i)) (hs : ∀ i, u i ∈ (generated r Finset.univ).radical)
    [Module.Finite K (R ⧸ generated u Finset.univ)]
    (hr : Chain u ∅) (ht : TopBound u H)
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {a : Family r}
    (ha : Homogeneous r (ChartDegree r H) (p+1) q a) (hz : coboundary r a = 0) :
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = coboundary r b := by
  let v : ι ⊕ σ → R := Sum.elim r u
  let e : ι ↪ ι ⊕ σ := Function.Embedding.inl
  let g : σ ↪ ι ⊕ σ := Function.Embedding.inr
  have hv : DegreeRules v H := ⟨h.zero,h.one,h.mul,by
    rintro (i|j)
    · exact h.coord i
    exact hu j⟩
  have hred : Redundant v (Finset.univ.map e) := by
    apply redundant_of_radical
    rw [generated_map e (show ∀ i, v (e i) = r i from fun _ => rfl)]
    rintro (i|j)
    · exact Ideal.le_radical (generator_mem r (Finset.mem_univ i))
    exact hs j
  obtain ⟨B,hB,⟨A⟩⟩ := parameters_on_image (u := u) G hv.coord g (fun _ => rfl) hr ht
  exact A.refined G hv e hred hq ha hz

end Stage
end CharTwo.Vertex
