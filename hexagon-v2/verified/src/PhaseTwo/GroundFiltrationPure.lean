import PhaseTwo.HeightKernelRankLayer

/-! # Finite pure-height representations and the dimension of their geometric top spaces -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck
open _root_.PhaseTwo.ABDegree _root_.PhaseTwo.HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {L A N : Type} [Field L] [CharP L 2] [CommRing A] [Algebra L A]
    [Algebra.FiniteType L A] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {G : AffineGroup L A} {Z : G.Representation N} {F : G.Flag} {d : F.Data}
    {m : ℤ}


structure PureLayer (d : F.Data) (Z : G.Representation N) (m : ℤ) : Prop where
  finite : Module.Finite L N
  good : Nonempty (GoodFiltrationSub d Z ⊤)
  upper : d.W Z m = ⊤
  lower : d.W Z (m-1) = ⊥

namespace PureLayer
variable (h : PureLayer d Z m)

include h
omit [CharP L 2] [Algebra.FiniteType L A] in
theorem top (μ : F.P) (hμ : d.height μ = m) :
    topWeight d Z ⊤ μ = d.weight Z μ := by
  rw [topWeight,hμ,h.upper,top_inf_eq,top_inf_eq]

omit [CharP L 2] [Algebra.FiniteType L A] in
theorem label (μ : F.P) (hμ : 0 < multiplicity d Z ⊤ μ) : d.height μ = m := by
  have ht : topWeight d Z ⊤ μ ≠ ⊥ := by
    intro he
    rw [HeightKernel.multiplicity,he] at hμ
    simp at hμ
  obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp ht
  have hle : d.height μ ≤ m :=
    (d.split Z).height_le ((d.split Z).bound (h.upper.ge Submodule.mem_top)) hx.2 hn
  exact le_antisymm hle (by
    by_contra he
    have hv := d.W_mono Z (show d.height μ ≤ m-1 by omega) hx.1.2
    rw [h.lower] at hv
    exact hn hv)

omit [CharP L 2] [Algebra.FiniteType L A] in
theorem detect {I : Finset F.P} (hi : ∀ μ, μ ∈ I ↔ 0 < multiplicity d Z ⊤ μ) (x : N)
    (hz : ∀ μ ∈ I, ∀ g, (d.split Z).proj μ (Z.onPoints g x) = 0) : x = 0 := by
  let := h.finite
  suffices hx : x ∈ d.W Z (m-1) by rw [h.lower] at hx; exact hx
  intro g μ hm
  rcases le_or_gt (d.height μ) m with hl|hl
  · by_contra hn
    have ht : (d.split Z).proj μ (Z.onPoints g x) ∈ topWeight d Z ⊤ μ := by
      rw [h.top μ (by change m-1 < d.height μ at hm; omega)]
      exact (d.split Z).weight_proj _ _
    have hpos : 0 < multiplicity d Z ⊤ μ :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨_,ht⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
    exact hn (hz μ ((hi μ).mpr hpos) g)
  exact h.upper.ge (Submodule.mem_top (x := x)) g μ hl

theorem labels (red : G.Reductive) :
    ∃ I : Finset F.P, (∀ μ, μ ∈ I ↔ 0 < multiplicity d Z ⊤ μ) ∧
      (∀ μ ∈ I, d.Dominant μ ∧ d.height μ = m ∧ Module.Finite L (d.nabla μ)) ∧
      Module.finrank L N = ∑ μ ∈ I, Module.finrank L (d.weight Z μ) *
        Module.finrank L (d.nabla μ) := by
  classical
  let := h.finite
  obtain ⟨J⟩ := h.good
  obtain ⟨n,hn⟩ := common_stage J (le_refl ⊤)
  have eq : J.stage n = ⊤ := le_antisymm (J.le _) hn
  have hform := prefix_rank red J n
  rw [eq] at hform
  obtain ⟨I,hi,hr⟩ := hform
  refine ⟨I,hi,fun μ hμ => ?_,?_⟩
  · have hc : 0 < factorCount J μ n := by rw [count_factors red J μ eq]; exact (hi μ).mp hμ
    obtain ⟨i,hi'⟩ := Finset.card_pos.mp hc
    obtain ⟨_,_,⟨s⟩⟩ := Finset.mem_filter.mp hi'
    exact ⟨s.dominant,h.label μ ((hi μ).mp hμ),Module.Finite.of_surjective s.q s.onto⟩
  have hh := hr I (Finset.Subset.refl I)
  rw [finrank_top] at hh
  refine hh.trans (Finset.sum_congr rfl fun μ hμ => ?_)
  rw [HeightKernel.multiplicity,h.top μ (h.label μ ((hi μ).mp hμ))]

end PureLayer

end
end PhaseTwo.GroundFiltration
