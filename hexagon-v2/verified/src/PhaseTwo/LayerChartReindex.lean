import PhaseTwo.LayerChartIdentification

/-! # Transport of every filtration step with the original ground subspaces unchanged -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {P Q : Submodule K M}
    {a b : Decomposition V P Q}
variable {R : ℕ → ℤ → Submodule K M} {U Y : Layers V R}
    {base : ℕ → Submodule K M} {T : Submodule K M}

abbrev Reindex (U Y : Layers V R) := ∀ q m, Identification (U q m) (Y q m)

namespace Reindex
variable (r : Reindex U Y)

def symm : Reindex Y U := fun q m => (r q m).symm

def label : Label Y ≃ Label U where
  toFun l := ⟨l.1,l.2.1,(r l.1 l.2.1).e l.2.2⟩
  invFun l := ⟨l.1,l.2.1,(r l.1 l.2.1).e.symm l.2.2⟩
  left_inv l := by simp only [Equiv.symm_apply_apply]
  right_inv l := by simp only [Equiv.apply_symm_apply]

theorem seen (l : Label Y) :
    Seen U P (r.label l) ↔ Seen Y P l := by
  rcases l with ⟨q,m,i⟩
  change (∃ x : R q m, x.val ∈ P ∧ HeightKernel.project (R q (m-1)) (R q m) x ∈
    (U q m).space ((r q m).e i) ∧ _ ) ↔ _
  rw [(r q m).space]
  rfl

theorem appears (l : Label Y) :
    Appears U P Q (r.label l) ↔ Appears Y P Q l :=
  and_congr (r.seen l) (not_congr (r.seen l))

theorem step {l : Label Y} (h : Step Y base P Q l) :
    Step U base P Q (r.label l) := by
  rcases l with ⟨q,m,i⟩
  obtain ⟨hf,ho,S,hi,hp,hq⟩ := h
  refine ⟨(r q m).factor hf,?_,S.map (r q m).e.toEmbedding,?_,?_,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := r.label.surjective j
    rw [r.appears,ho,r.label.injective.eq_iff]
  · rintro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    exact hi (((r q m).e.injective he) ▸ hj)
  · exact hp.trans (congrArg (base q ⊔ ·) ((r q m).cut S).symm)
  have he := (r q m).cut (insert i S)
  rw [Finset.map_insert] at he
  exact hq.trans (congrArg (base q ⊔ ·) he.symm)

theorem step_iff (l : Label Y) : Step U base P Q (r.label l) ↔ Step Y base P Q l := by
  refine ⟨fun h => ?_,r.step⟩
  have h' : Step Y base P Q (r.label.symm (r.label l)) := r.symm.step h
  rwa [Equiv.symm_apply_apply] at h'

include r in
theorem link (h : Link Y base P Q) : Link U base P Q :=
  ⟨h.1,h.2.1,h.2.2.imp_right (fun ⟨l,hl⟩ => ⟨r.label l,r.step hl⟩)⟩

def move (J : Filtration Y base T) : Filtration U base T where
  stage := J.stage
  zero := J.zero
  mono := J.mono
  le := J.le
  exhaustive := J.exhaustive
  strict := J.strict
  stable := J.stable
  step n := r.link (J.step n)

theorem move_stages (J : Filtration Y base T) : (r.move J).stage = J.stage := rfl

end Reindex
end
end PhaseTwo.LayerChart
