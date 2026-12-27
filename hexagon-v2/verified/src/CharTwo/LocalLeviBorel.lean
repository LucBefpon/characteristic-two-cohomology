import CharTwo.LocalRankOnePerfect

/-!
# Maximality of the two solvable halves

For an intermediate subgroup containing the selected torus one can
adjoin the ambient torus and then intersect back exactly. This makes
the ambient parameter integration theorem applicable. A solvable
enlargement cannot acquire an opposite parameter, so tangent
generation proves equality.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
open scoped Pointwise
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} {v : G.lie} {J : Subgroup (G.Point K)} {x : G.Point K}
    (L : LeviInput p a)

theorem absorb (hf : L.Full) (hs : L.S.τ.range ≤ J) (hj : J ≤ L.subgroup)
    (hx : x ∈ L.subgroup) (he : x ∈ F.T.τ.range ⊔ J) : x ∈ J := by
  have h' : x ∈ (F.T.τ.range : Set (G.Point K)) * (J : Set (G.Point K)) := by
    rw [← (L.normalizes hf hs hj).product]
    exact he
  obtain ⟨t,ht,y,hy,rfl⟩ := h'
  have ht' : t ∈ L.subgroup := (L.subgroup.mul_mem_cancel_right (hj hy)).mp hx
  exact J.mul_mem (hs (L.points t ht (L.value ht'))) hy

theorem signed_mem (e : Bool) (hb : b ∈ d.roots) : signed e b ∈ d.signedRoots := by
  cases e
  · exact negative_signed hb
  · exact positive_signed hb

theorem signed_perp (hs : b ∈ d.signedRoots) (hp : Lattice.pair b (d.coroot a) = 0) :
    ∃ e c, c ∈ d.perp d.roots a ∧ signed e c = b := by
  rcases (d.mem_signedRoots _).mp hs with h|h
  · exact ⟨true,b,Finset.mem_filter.mpr ⟨h,hp⟩,rfl⟩
  exact ⟨false,-b,Finset.mem_filter.mpr ⟨h,by rw [neg_pair,hp,neg_zero]⟩,neg_neg _⟩

variable [Infinite K] [CharP K 2] (h : p.RootSpaces)

include h in
theorem line_spans (e : Bool) (hb : b ∈ d.perp d.roots a) (hw : F.T.Weight (signed e b) v) :
    ∃ c : K, v = c • (line p e b hb).vector := by
  cases e
  · exact h.minus b (Finset.mem_filter.mp hb).1 v hw
  · exact h.plus b (Finset.mem_filter.mp hb).1 v hw

omit [CharP K 2] in
theorem solvable (e : Bool) : G.SolvableConnected (L.half e) := by
  let _ := (F.side_borel e).1.2.2
  exact ⟨L.half_closed e,L.half_connected e,Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (L.half_side e))⟩

theorem only_side {e j : Bool} (hs : Group.IsSolvable J) (ha : L.half e ≤ J)
    (hb : b ∈ d.perp d.roots a) (hm : ∀ x, (line p j b hb).u x ∈ J) : j = e := by
  have he (x) := ha (L.line_half e hb x)
  have hr := (Finset.mem_filter.mp hb).1
  cases e <;> cases j
  · rfl
  · exact ((p.root b hr).not_solvable hr hm he hs).elim
  · exact ((p.root b hr).not_solvable hr he hm hs).elim
  · rfl

variable [IsAlgClosed K] [Algebra.FiniteType K A]
    (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble)
    (hs : G.SolvableConnected J) (hj : J ≤ L.subgroup)
include hf r hr hs hj

theorem integrate (ht : L.S.τ.range ≤ J) (e : Bool) (hb : b ∈ d.perp d.roots a)
    (hv : v ∈ subgroupLie (F.T.τ.range ⊔ J)) (hn : v ≠ 0) (hw : F.T.Weight (signed e b) v)
    (x : K) : (line p e b hb).u x ∈ J := by
  apply L.absorb hf ht hj (L.line_sub e hb x)
  have h₁ := signed_mem e (Finset.mem_filter.mp hb).1
  have h₂ := (L.normalizes hf ht hj).closed_sup F.T.closed F.T.connected_points hs.1 hs.2.1
  apply r.support.parameter_mem hr h₁ le_sup_left (Hull.connected_sup F.T.connected_points hs.2.1)
    h₂ (line p e b hb) _ x
  obtain ⟨c,he⟩ := r.spans (d.signedRoot_ne ⟨_,h₁⟩) hw hn (line p e b hb).vector_weight
  rw [he]
  exact Submodule.smul_mem _ _ hv

include h in
theorem maximal (e : Bool) (ha : L.half e ≤ J) : J = L.half e := by
  have ht := (L.torus_half e).trans ha
  have hl : F.T.τ.range ⊔ J ≤ d.lineCentralizer a :=
    sup_le (d.torus_lineCentralizer _) (hj.trans L.centralizes)
  have hk : F.T.τ.range ⊔ J ≤ F.T.τ.range ⊔ L.half e := by
    apply F.T.generate (Hull.connected_sup F.T.connected_points hs.2.1)
      (le_inf le_sup_left le_sup_left) r.central
    intro i hi v hv hn hw
    have hp := lineCentralizer_weight (Hull.lie_le hl hv) hw hn
    obtain ⟨j,b,hb,rfl⟩ := signed_perp ((d.mem_signedRoots _).mpr (h.support i hi v hn hw)) hp
    have hu := L.integrate hf r hr hs hj ht j hb hv hn hw
    have he := L.only_side hs.2.2 ha hb hu
    subst j
    obtain ⟨c,hc⟩ := line_spans h e hb hw
    rw [hc]
    apply (line p e b hb).velocity _ c
    intro x
    exact ⟨(show J ≤ F.T.τ.range ⊔ J from le_sup_right) (hu x),
      (show L.half e ≤ F.T.τ.range ⊔ L.half e from le_sup_right) (L.line_half e hb x)⟩
  exact le_antisymm (fun x hx => L.absorb hf (L.torus_half e) (L.half_sub e) (hj hx)
    (hk ((show J ≤ F.T.τ.range ⊔ J from le_sup_right) hx))) ha

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
