import CharTwo.SymbolPathSubgroup

/-!
# Switching all root subgroups by the actual cascade representative

It suffices that the indicated root vectors span the nonzero
adjoint weight spaces. No assumption on conjugates of the root
parameters by normalizer representatives is required.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

namespace RootGroups
variable (p : d.RootGroups)

structure RootSpaces : Prop where
  support : d.RootSupport
  plus : ∀ a (ha : a ∈ d.roots) (v : G.lie), F.T.Weight a v →
    ∃ c : K, v = c • (p.root a ha).plus.vector
  minus : ∀ a (ha : a ∈ d.roots) (v : G.lie), F.T.Weight (-a) v →
    ∃ c : K, v = c • (p.root a ha).minus.vector

namespace RootSpaces
variable {p} (h : p.RootSpaces)
include h

theorem plus_nonzero (ha : a ∈ d.roots) : (p.root a ha).plus.vector ≠ 0 := by
  obtain ⟨_,v,_,hv,hw⟩ := (d.positive a).mp ha
  obtain ⟨c,hc⟩ := h.plus a ha v hw
  exact fun he => hv (by rw [hc,he,smul_zero])

theorem minus_nonzero (ha : a ∈ d.roots) : (p.root a ha).minus.vector ≠ 0 := by
  let r := p.root a ha
  have hw := r.implements.adjoint r.plus.vector_weight
  rw [d.reflection_neg a ha] at hw
  obtain ⟨c,hc⟩ := h.minus a ha _ hw
  have hv : localAd r.n r.plus.vector ≠ 0 := (localAdEquiv r.n).map_ne_zero_iff.mpr (h.plus_nonzero ha)
  exact fun he => hv (by rw [hc,he,smul_zero])

theorem positive_generated (ha : 0 < d.height a) : Path.Generated F F.plus a := by
  intro v hv hw
  have hn : a ≠ 0 := fun he => by rw [he,d.height_zero] at ha; exact lt_irrefl _ ha
  rcases h.support a hn v hv hw with hp|hm
  · obtain ⟨c,hc⟩ := h.plus a hp v hw
    exact ⟨(p.root a hp).plus,c,fun x => ((p.root a hp).positive x).1,hc⟩
  · have he : d.height (-a) = -d.height a := neg_pair _ _
    have := h.support.positive _ hm
    omega

theorem negative_generated (ha : d.height a < 0) : Path.Generated F F.minus a := by
  have hn : a ≠ 0 := fun he => by rw [he,d.height_zero] at ha; exact lt_irrefl _ ha
  have he (x : F.P) (hx : x ∈ d.roots) : Path.Generated F F.minus (-x) := by
    intro v _ hv
    obtain ⟨c,hc⟩ := h.minus x hx v hv
    exact ⟨(p.root x hx).minus,c,fun t => ((p.root x hx).negative t).1,hc⟩
  intro v hv hw
  rcases h.support a hn v hv hw with hp|hm
  · exact (ha.not_ge (h.support.positive _ hp).le).elim
  · have hx := he _ hm
    rw [neg_neg] at hx
    exact hx v hv hw

theorem positive_conjugate (q : F.Parameter a) (ha : 0 < d.height a) (x : K) :
    p.n⁻¹ * q.u x * p.n ∈ F.minus := by
  have ht : d.height (d.cascadeAction a) < 0 := by rw [h.support.signed.height]; omega
  have hn : d.cascadeAction a ≠ 0 := fun he => by
    rw [he,d.height_zero] at ht
    exact lt_irrefl _ ht
  have he := (q.moved_scaled p.n p.implements).into F.minus h.support hn (by
    intro n hn'
    apply h.negative_generated
    change Lattice.pair _ d.twiceRho < 0
    rw [smul_pair]
    exact mul_neg_of_pos_of_neg (by omega) ht) x
  rw [q.moved_at,(h.support.strong p).n_inv] at he
  rwa [(h.support.strong p).n_inv]

theorem negative_conjugate (q : F.Parameter a) (ha : d.height a < 0) (x : K) :
    p.n⁻¹ * q.u x * p.n ∈ F.plus := by
  have ht : 0 < d.height (d.cascadeAction a) := by rw [h.support.signed.height]; omega
  have hn : d.cascadeAction a ≠ 0 := fun he => by
    rw [he,d.height_zero] at ht
    exact lt_irrefl _ ht
  have he := (q.moved_scaled p.n p.implements).into F.plus h.support hn (by
    intro n hn'
    apply h.positive_generated
    change 0 < Lattice.pair _ d.twiceRho
    rw [smul_pair]
    exact mul_pos (by omega) ht) x
  rw [q.moved_at,(h.support.strong p).n_inv] at he
  rwa [(h.support.strong p).n_inv]

theorem upper {g : G.Point K} (hg : g ∈ F.U) : p.n⁻¹*g*p.n ∈ F.Uminus := by
  apply unipotents_conj hg
  let M := F.minus.toSubmonoid.comap (MulAut.conj p.n⁻¹).toMonoidHom
  have hm : g ∈ M := by
    refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.upper hg)
    rintro _ ⟨a,ha,x,rfl⟩
    change p.n⁻¹ * (p.root a ha).plus.u x * p.n⁻¹⁻¹ ∈ F.minus
    rw [inv_inv]
    exact h.positive_conjugate _ (h.support.positive _ ha) x
  change p.n⁻¹*g*p.n⁻¹⁻¹ ∈ F.minus at hm
  rwa [inv_inv] at hm

theorem lower {g : G.Point K} (hg : g ∈ F.Uminus) : p.n⁻¹*g*p.n ∈ F.U := by
  apply unipotents_conj hg
  let M := F.plus.toSubmonoid.comap (MulAut.conj p.n⁻¹).toMonoidHom
  have hm : g ∈ M := by
    refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.lower hg)
    rintro _ ⟨a,ha,x,rfl⟩
    change p.n⁻¹ * (p.root a ha).minus.u x * p.n⁻¹⁻¹ ∈ F.plus
    rw [inv_inv]
    have he : d.height (-a) = -d.height a := neg_pair _ _
    exact h.negative_conjugate _ (he.trans_lt (neg_lt_zero.mpr (h.support.positive _ ha))) x
  change p.n⁻¹*g*p.n⁻¹⁻¹ ∈ F.plus at hm
  rwa [inv_inv] at hm

end RootSpaces
end RootGroups
end
end CharTwo.AffineGroup.Flag.Data
