import CharTwo.CascadeVector
import CharTwo.CascadeCurve

/-! # Off-origin geometry for the specific polynomial cascade family -/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

private theorem unit_other (K : Type) [Field K] [Infinite K] : ∃ u : Kˣ, u ≠ 1 := by
  by_contra! h
  exact one_ne_zero (Lattice.powers_separate (K := K) (n := 1) fun u => (zpow_one u).trans (h u))

omit [IsAlgClosed K] in
private theorem vary {M : Type} [AddCommGroup M] [Module K M] {v : F.P → M}
    {a : F.P} (ha : a ∈ d.cascade) (u : Kˣ) :
    (∑ i ∈ d.cascade, (↑(if i = a then u else 1) : K) • v i) - ∑ i ∈ d.cascade, v i =
      ((u : K)-1) • v a := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,sub_smul,one_smul]
  · intro b _ h
    rw [ite_eq_right h,Units.val_one,one_smul,sub_self]
  · exact fun h => (h ha).elim

theorem CascadeVector.nonzero {x : G.lie} {v : F.P → G.lie} (h : d.CascadeVector x v)
    {a : F.P} (ha : a ∈ d.cascade) (hv : v a ≠ 0) : x ≠ 0 := by
  obtain ⟨u,hu⟩ := unit_other K
  have he := vary (v := v) ha u
  obtain ⟨t,ht⟩ := h.translate (fun i => if i = a then u else 1)
  rw [← ht,h.sum] at he
  intro hx
  rw [hx,map_zero,sub_zero] at he
  exact smul_ne_zero (sub_ne_zero.mpr (show (u : K) ≠ 1 from fun e => hu (Units.ext e))) hv he.symm

namespace RootGroups
variable {p : d.RootGroups} {l : List ↥d.roots} {v : F.P → G.lie}

theorem Separate.nz (h : p.Separate l v) {a : F.P} (ha : a ∈ d.cascade) : v a ≠ 0 := by
  obtain ⟨u,hu⟩ := unit_other K
  intro he
  let f (j : d.cascade) := if j.val = a then u else 1
  have hs : d.weighted v f = d.weighted v 1 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = a
    · rw [hi,he,smul_zero,smul_zero]
    · rw [show f i = 1 from ite_eq_right hi]
      rfl
  have ht := (h 0 0 f 1 (by rw [hs])).2
  exact hu ((ite_eq_left rfl).symm.trans (congrFun ht ⟨a,ha⟩))

end RootGroups

namespace OrdinaryData
variable [CharP K 2] [Algebra.FiniteType K A] (p : d.OrdinaryData)
  (h : p.parameters.Strong) {a : F.P} (ha : a ∈ d.cascade) {l : List ↥d.roots}
  (hi : p.parameters.Separate l p.parameters.vectors)

include ha hi in
omit [Algebra.FiniteType K A] in
theorem velocity_ne : (p.parameters.curve h).tangent ≠ 0 :=
  (p.parameters.cascadeVector h).nonzero ha (hi.nz ha)

include ha hi in
theorem offzero [IsDomain A] (s : G.Smooth) (ht : F.T.SelfCentralizing)
    (hc : CommutingPositions F (p.parameters.vectors a)) (hb : F.T.RootBounds s d.D) :
    d.Offzero (p.parameters.curve h).tangent :=
  p.parameters.offzero l p.parameters.vectors (p.parameters.cascadeVector h)
    (p.parameters.curve h).tangent_rsq ha (hi.nz ha) ht hc hb p.positive
    (p.expansion.rank p.representative.involutive) hi

end OrdinaryData
end
end CharTwo.AffineGroup.Flag.Data
