import CharTwo.LocalResidualTransport
import CharTwo.LocalCommuting
import CharTwo.SymbolCascadeSwitch

/-!
# Reduction of the residual bound to dominant roots

Maximize height over root weights met by conjugation of a given vector.
A negative simple pairing would permit a strictly higher weight.
This reduction does not postulate Weyl transitivity within each length.
-/

namespace CharTwo.AffineGroup.Flag.Data.RootGroups
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}

theorem vectors_square (p : d.RootGroups) {a : F.P} (ha : a ∈ d.roots) :
    G.rsq (p.vectors a) = 0 := by
  rw [p.vectors_eq ha]
  exact Parameter.vector_square _

namespace RootSpaces
variable (h : p.RootSpaces)
include h

omit [Algebra.FiniteType K A] in
theorem dominant_position {x : G.lie} (hx : F.T.RootVector x) :
    ∃ a ∈ d.roots, d.Dominant a ∧ ∃ g : G.Point K, F.T.Weight (-a) (localAd g x) := by
  classical
  obtain ⟨hn,b,hb,hw⟩ := hx
  let R := d.roots.filter (fun a => ∃ g : G.Point K, F.T.Weight (-a) (localAd g x))
  have hr : R.Nonempty := by
    rcases h.support b hb _ hn hw with h' | h'
    · have he := (p.root b h').implements.adjoint hw
      rw [d.reflection_neg b h'] at he
      exact ⟨b,Finset.mem_filter.mpr ⟨h',_,he⟩⟩
    exact ⟨-b,Finset.mem_filter.mpr ⟨h',1,by rw [neg_neg,localAd_one];exact hw⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image R d.height hr
  obtain ⟨ha,g,hg⟩ := Finset.mem_filter.mp ha
  refine ⟨a,ha,?_,g,hg⟩
  intro c hc
  by_contra! he
  have hpos : d.rootReflection c a ∈ d.roots :=
    (h.support.signed _ hc _ ha).resolve_right fun h' =>
      he.not_ge (h.support.signed.reflected_positive hc ha h').le
  have hv := (p.root _ hc).implements.adjoint hg
  rw [map_neg,← localAd_mul] at hv
  have hl := hmax _ (Finset.mem_filter.mpr ⟨hpos,_,hv⟩)
  have hh := mul_neg_of_neg_of_pos he (h.support.positive _ hc)
  rw [reflection_apply,height,sub_pair,smul_pair] at hl
  unfold height at hh hl
  omega

omit [Algebra.FiniteType K A] in
theorem dominant_multiple {x : G.lie} (hx : F.T.RootVector x) :
    ∃ a ∈ d.roots, d.Dominant a ∧ ∃ (g : G.Point K) (c : K), c ≠ 0 ∧
      x = c • localAd g (p.vectors a) := by
  obtain ⟨a,ha,h₀,g,hg⟩ := h.dominant_position hx
  obtain ⟨c,hc⟩ := h.minus a ha _ hg
  have he : x = c • localAd g⁻¹ (p.vectors a) := by
    rw [p.vectors_eq ha,← map_smul,← hc,← localAd_mul,inv_mul_cancel,localAd_one]
  exact ⟨a,ha,h₀,g⁻¹,c,fun hz => hx.1 (by rw [he,hz,zero_smul]),he⟩

theorem root_bounds {s : G.Smooth} {n : ℕ}
    (hb : ∀ a (ha : a ∈ d.roots), d.Dominant a →
      ResidualBound s (p.vectors a) (p.vectors_square ha) n) :
    F.T.RootBounds s n := by
  intro x _ hx
  obtain ⟨a,ha,hd,g,c,hc,he⟩ := h.dominant_multiple hx
  exact (hb a ha hd).move g hc he

end RootSpaces
end
end CharTwo.AffineGroup.Flag.Data.RootGroups
