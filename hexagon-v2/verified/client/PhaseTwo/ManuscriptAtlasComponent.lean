import PhaseTwo.ManuscriptAtlasGerm
import PhaseTwo.ManuscriptEmbeddingCharts

/-!
# Translations at the generic points of all components
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable [Algebra.FiniteType K A] {H : Subgroup (G.Point K)}

theorem factor (hc : G.Connected (H : Set (G.Point K))) {a : A} (ha : G.ε a ≠ 0)
    (g : G.Point K) (hg : g ∈ H) :
    ∃ h ∈ H, h.eval a ≠ 0 ∧ (h⁻¹*g).eval a ≠ 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let b := G.σ (G.regularR g a)
  have ev (h : G.Point K) : h.eval b = (h⁻¹*g).eval a := G.regular_right a g h⁻¹
  by_contra hn
  have hz : a*b ∈ vanishIdeal (H : Set (G.Point K)) := by
    intro h hh
    rw [map_mul,ev]
    by_cases h₀ : h.eval a = 0
    · rw [h₀,zero_mul]
    rw [show (h⁻¹*g).eval a = 0 from by_contra (fun h₁ => hn ⟨h,hh,h₀,h₁⟩),mul_zero]
  rcases hc.prime.mem_or_mem hz with h|h
  · exact ha (h 1 H.one_mem)
  have he := h g hg
  rw [ev,inv_mul_cancel] at he
  exact ha he

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem Stable.ring [IsNoetherianRing T] (h : Stable X H Z)
    (hc : G.Connected (H : Set (G.Point K))) (hp : P ∈ Z.minimalPrimes)
    (hs : Stalk P L I) (g : G.Point K) (hg : g ∈ H) (x : E) (hx : x ∈ L) :
    translate X E g x ∈ L := by
  obtain ⟨s,hs',hz⟩ := separate hp
  obtain ⟨a,ha,hu⟩ := h P hp.1.1 hp.1.2 s hs'
  have near (f : G.Point K) (hf : f ∈ H) (hn : f.eval a ≠ 0) (y : E) (hy : y ∈ L) :
      translate X E f y ∈ L := by
    obtain ⟨Q,hq,hzq,hsq,ht⟩ := hu f hf hn
    have le : P ≤ Q := by
      intro b hb
      obtain ⟨n,he⟩ := hz _ hb
      exact (hq.mem_or_mem (hq.mem_of_pow_mem n (hzq he))).resolve_right hsq
    obtain ⟨b,c,hb,he⟩ := ht y ((germ_iff hs).mpr hy)
    exact (germ_iff hs).mp ⟨b,c,mt (@le b) hb,he⟩
  obtain ⟨f,hf,h₁,h₂⟩ := factor hc ha g hg
  have ht := near f hf h₁ _ (near _ (H.mul_mem (H.inv_mem hf) hg) h₂ x hx)
  rwa [←ChartModel.translate_mul,mul_inv_cancel_left] at ht

theorem Stable.ideal [IsNoetherianRing T] (h : Stable X H Z)
    (hc : G.Connected (H : Set (G.Point K))) (hp : P ∈ Z.minimalPrimes)
    (hs : Stalk P L I) (g : G.Point K) (hg : g ∈ H) (x : E) (hx : x ∈ idealSet I) :
    translate X E g x ∈ idealSet I := by
  obtain ⟨hx,hx'⟩ := hx
  let u : L := ⟨_,h.ring hc hp hs g hg x hx⟩
  refine ⟨u.property,?_⟩
  by_contra hn
  obtain ⟨v,hv⟩ := (hs.unit u hn).exists_right_inv
  let z : L := ⟨_,h.ring hc hp hs g⁻¹ (H.inv_mem hg) v v.property⟩
  have he : (⟨x,hx⟩ : L) * z = 1 := by
    have e := congrArg (translate X E g⁻¹) (show translate X E g x * (v : E) = 1 from
      congrArg Subtype.val hv)
    rw [map_mul,map_one,←ChartModel.translate_mul,inv_mul_cancel,ChartModel.translate_one] at e
    exact Subtype.ext e
  have hh := I.mul_mem_right z hx'
  rw [he] at hh
  obtain ⟨_,_,_,_,_,rfl⟩ := hs
  exact (show (IsLocalRing.maximalIdeal L).IsMaximal from inferInstance).ne_top ((Ideal.eq_top_iff_one _).mpr hh)

end
end PhaseTwo.ManuscriptEmbedding.Atlas
