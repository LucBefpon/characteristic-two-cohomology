import CharTwo.SectionData
import CharTwo.VertexRhoParity

/-!
# Infinitesimal constancy of the highest section in weight 2ρ

The ordinary highest-weight bound kills each positive derivative.
For the lower invariance needed by that bound, induction on root
height reduces the sole weight-zero term to a coroot derivative.
-/

noncomputable section
namespace CharTwo.AffineGroup

open CharTwo.Lattice Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {v : G.lie} {x : A}

namespace Cartier

omit [Infinite K] in
theorem lower_of_generators (r : d.RootGroups)
    (h : ∀ a, ∀ ha : a ∈ d.roots, ∀ t, G.regularR ((r.root a ha).minus.u t) x = x) :
    Lower F x := by
  intro u hu
  have hcl := r.lower hu
  clear hu
  induction hcl using Submonoid.closure_induction with
  | mem _ h' =>
    obtain ⟨a,ha,t,rfl⟩ := h'
    exact h a ha t
  | one => rw [map_one,one_apply_eq_self]
  | mul u w _ _ ih ik => rw [map_mul,mul_apply_eq_comp,ik,ih]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem lower_derivative (r : d.RootGroups) (hx : Lower F x)
    (h : ∀ b, ∀ hb : b ∈ d.roots, ∀ n, 0 < n →
      field G ((r.root b hb).minus.term v n) x = 0) :
    Lower F (field G v x) := by
  apply lower_of_generators r
  intro b hb t
  obtain ⟨N,hN,he⟩ := (r.root b hb).minus.expansion v
  rw [conjugate,hx _ ((r.root b hb).negative t),he,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < N))]
  · rw [pow_zero,one_smul,Flag.Parameter.term_zero]
  intro i _ hi
  rw [map_smul,LinearMap.smul_apply,h b hb i (Nat.pos_of_ne_zero hi),smul_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem lower_derivative_zero (sep : G.separating)
    (hct : d.ContractsBoth) (B : BigCell d.weights)
    (hx : x ∈ d.inducedSpace b) (ht : x ∈ d.weights.eig G.regularL b)
    (hv : F.T.Weight a v) (ha : 0 < d.height a) (hl : Lower F (field G v x)) :
    field G v x = 0 := by
  have hi : field G v x ∈ d.inducedSpace (b-a) := by
    rw [induced_iff sep,neg_sub,sub_eq_neg_add]
    exact ⟨((induced_iff sep).mp hx).1.field_shift hv,hl⟩
  have he : field G v x ∈ d.weights.eig G.regularL b := by
    intro t th
    rw [← commute sep,ht t th,map_smul]
  by_contra hn
  have hb := Flag.Data.inducedSpace_height B hct hi he hn
  change d.linearHeight b ≤ d.linearHeight (b-a) at hb
  rw [map_sub] at hb
  change 0 < d.linearHeight a at ha
  omega

omit [Infinite K] in
theorem ad_symm (v w : G.lie) : G.model.ad v w = G.model.ad w v := by
  apply Subtype.ext
  rw [G.model_ad,G.model_ad,add_comm]

end Cartier

namespace Flag.Data.SectionData
open CharTwo.AffineGroup.Cartier

variable [CharP K 2] [Algebra.FiniteType K A]
    (p : d.SectionData) (h : p.parameters.RootSpaces) (hr : d.NoDouble)

abbrev rhoIndex (h : p.parameters.RootSpaces) : d.Λ :=
  regularWeight h.support.signed p.opposes

abbrev highestRho (h : p.parameters.RootSpaces) : A :=
  p.topSection (p.rhoIndex h)

omit [Algebra.FiniteType K A] in
theorem highestRho_mem : p.highestRho h ∈ d.inducedSpace d.rootSum :=
  p.topSection_mem (p.rhoIndex h)

include hr

theorem highestRho_coroot (ha : a ∈ d.roots) (hv : F.T.Weight a v) :
    field G ((p.parameters.root a ha).minus.term v 1) (p.highestRho h) = 0 := by
  obtain ⟨c,rfl⟩ := h.plus a ha v hv
  have he := ((induced_iff p.separates).mp (p.highestRho_mem h)).1
  rw [Parameter.term_one,ad_symm,map_smul,(p.parameters.root a ha).coroot_bracket ha,
    map_smul,LinearMap.smul_apply,he.tangent p.separates (p.parameters.root a ha).coroot_mem,
    h.support.signed.tangent_zero hr ha,zero_smul,smul_zero]

theorem highestRho_derivative (ha : a ∈ d.roots) (hv : F.T.Weight a v) :
    field G v (p.highestRho h) = 0 := by
  suffices ∀ n : ℕ, ∀ a ∈ d.roots, d.height a < n → ∀ v : G.lie, F.T.Weight a v →
      field G v (p.highestRho h) = 0 by
    exact this ((d.height a).toNat+1) a ha (by omega) v hv
  intro n
  induction n with
  | zero =>
    intro i hi hi'
    have := p.positive _ hi
    omega
  | succ n ih =>
    intro i hi hi' w hw
    have hm := p.highestRho_mem h
    apply lower_derivative_zero p.separates (p.parameters.contracts p.positive) p.big hm
      (p.topSection_high (p.rhoIndex h)).1 hw (p.positive _ hi)
    apply lower_derivative p.parameters (((induced_iff p.separates).mp hm).2)
    intro j hj m hm'
    let q := (p.parameters.root j hj).minus
    have ht := q.term_weight hw m
    by_cases hn : i + (m:ℤ) • -j = 0
    · rw [smul_neg,← sub_eq_add_neg,sub_eq_zero] at hn
      have hm₁ : m = 1 := by
        by_contra hc
        exact hr.multiple hj m (by omega) (hn ▸ hi)
      subst m
      rw [Nat.cast_one,one_smul] at hn
      subst i
      exact p.highestRho_coroot h hr hj hw
    by_cases hz : q.term w m = 0
    · change field G (q.term w m) _ = 0
      rw [hz,map_zero,LinearMap.zero_apply]
    rcases h.support _ hn _ hz ht with hp | hl
    · apply ih _ hp _ _ ht
      change d.linearHeight _ < _
      rw [map_add,map_zsmul,map_neg,smul_eq_mul,mul_neg]
      have hj' : 0 < d.linearHeight j := p.positive _ hj
      have hlt := mul_pos (show 0 < (m:ℤ) by omega) hj'
      change d.linearHeight i < _ at hi'
      omega
    obtain ⟨c,hc⟩ := h.minus _ hl _ (by rw [neg_neg];exact ht)
    change field G (q.term w m) _ = 0
    rw [hc,map_smul,LinearMap.smul_apply,
      (((induced_iff p.separates).mp hm).2).kills p.separates,smul_zero]

end Flag.Data.SectionData
end CharTwo.AffineGroup
