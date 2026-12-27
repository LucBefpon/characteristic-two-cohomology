import PhaseTwo.LayerChartReindex

/-! # Retaining all degree and height stages after relabelling -/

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

namespace Reindex
variable (r : Reindex U Y) {D : ℕ → Submodule K M}

theorem step_unique_iff (J : Filtration Y base T) (l : Label Y) :
    (∃! n, Step U base ((r.move J).stage n) ((r.move J).stage (n+1)) (r.label l)) ↔
      ∃! n, Step Y base (J.stage n) (J.stage (n+1)) l := by
  simp only [move_stages,r.step_iff]

include r in
theorem full (h : Full Y T D) : Full U T D := by
  obtain ⟨J,F,hj,hm,he,hq,hk,hi,hl⟩ := h.stages
  refine ⟨h.finite,fun q => r.move (J q),r.move F,hj,hm,he,hq,hk,?_,?_⟩
  · intro q l
    obtain ⟨l,rfl⟩ := r.label.surjective l
    exact (r.step_unique_iff (J q) l).trans (hi q l)
  intro l
  obtain ⟨l,rfl⟩ := r.label.surjective l
  exact (r.step_unique_iff F l).mpr (hl l)

end Reindex
end
end PhaseTwo.LayerChart
