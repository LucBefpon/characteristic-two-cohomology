import CharTwo.SymbolAttracting

/-!
# A rank-one cell inside a cocharacter fixed group

The two contracting groups, the two isolated lines and the torus
supply all velocities. Opposite limits then cancel both contracting
factors in the common translate identity for a fixed point.
-/
namespace CharTwo.AffineGroup.Flag.Data.RootLines
open CharTwo.Lattice
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a : F.P} {η : F.Y} (p : d.RootLines) (h : d.RootRank) (ha : a ∈ d.roots)
    (he : d.Isolates a η)

include h he in
theorem span {U : Submodule K G.lie} (h₁ : velocities (F.attracting η) ≤ U)
    (h₂ : velocities (p.upper a ha).line ≤ U) (h₃ : velocities F.T.τ.range ≤ U)
    (h₄ : velocities (p.lower a ha).line ≤ U) (h₅ : velocities (F.attracting (-η)) ≤ U) :
    ∀ v, v ∈ U := by
  have hP (b : F.P) (hb : b ∈ d.roots) (c : K) : c • (p.upper b hb).vector ∈ U := by
    by_cases hh : b = a
    · subst b
      exact h₂ ((p.upper _ _).line_velocity c)
    rcases lt_or_gt_of_ne (he.other b hb hh) with hm|hm
    · exact h₅ ((p.upper _ _).repels hm c)
    · exact h₁ ((p.upper _ _).attracts hm c)
  have hM (b : F.P) (hb : b ∈ d.roots) (c : K) : c • (p.lower b hb).vector ∈ U := by
    by_cases hh : b = a
    · subst b
      exact h₄ ((p.lower _ _).line_velocity c)
    have hn : Lattice.pair (-b) η ≠ 0 := by rw [neg_pair];exact neg_ne_zero.mpr (he.other _ hb hh)
    rcases lt_or_gt_of_ne hn with hm|hm
    · exact h₅ ((p.lower _ _).repels hm c)
    · exact h₁ ((p.lower _ _).attracts hm c)
  intro v
  obtain ⟨x,rfl⟩ := h.onto v
  rw [d.rootEmbedding_apply]
  refine U.add_mem (h₃ (F.T.velocity le_rfl x.1.property)) (U.sum_mem fun i _ => U.smul_mem _ ?_)
  rcases (d.mem_signedRoots _).mp i.property with hp|hm
  · obtain ⟨c,hc⟩ := h.spans (d.signedRoot_ne i) (p.upper _ hp).vector_weight (p.upper_ne _ hp)
      (d.signedVector_weight i)
    rw [hc]
    exact hP _ _ _
  · have hw : F.T.Weight i.val (p.lower _ hm).vector := by
      simpa only [neg_neg] using (p.lower _ hm).vector_weight
    obtain ⟨c,hc⟩ := h.spans (d.signedRoot_ne i) hw (p.lower_ne _ hm) (d.signedVector_weight i)
    rw [hc]
    exact hM _ _ _

def middle (p : d.RootLines) (ha : a ∈ d.roots) : Set (G.Point K) :=
  ((p.upper a ha).line : Set (G.Point K)) * (F.T.τ.range : Set (G.Point K)) *
    ((p.lower a ha).line : Set (G.Point K))

omit [Algebra.FiniteType K A] in
include he in
theorem fixed {x : G.Point K} (hx : x ∈ p.middle ha) : F.LineFixed η x := by
  obtain ⟨_,⟨_,⟨b,rfl⟩,_,⟨t,rfl⟩,rfl⟩,_,⟨c,rfl⟩,rfl⟩ := hx
  exact (((p.upper _ _).line_fixed he.root b).mul (LineFixed.torus η t)).mul
    ((p.lower _ _).line_fixed (by rw [neg_pair,he.root,neg_zero]) c)

variable [IsDomain A]
include h he

theorem decompose {g : G.Point K} (hg : F.LineFixed η g) :
    ∃ x ∈ p.middle ha, ∃ y ∈ p.middle ha, g = x*y⁻¹ := by
  have hm := ((ParametricSpace.subgroup (p.upper _ ha).line).mul
    (ParametricSpace.subgroup F.T.τ.range)).mul (ParametricSpace.subgroup (p.lower _ ha).line)
  have hu := ((ParametricSpace.subgroup (F.attracting η)).mul hm).mul
    (ParametricSpace.subgroup (F.attracting (-η)))
  have ha' := p.span h ha he (U := velocities (F.attracting η) ⊔
    (velocities (p.upper _ ha).line ⊔ velocities F.T.τ.range ⊔ velocities (p.lower _ ha).line) ⊔
    velocities (F.attracting (-η)))
    (le_sup_left.trans le_sup_left)
    (le_sup_left.trans (le_sup_left.trans (le_sup_right.trans le_sup_left)))
    (le_sup_right.trans (le_sup_left.trans (le_sup_right.trans le_sup_left)))
    (le_sup_right.trans (le_sup_right.trans le_sup_left)) le_sup_right
  obtain ⟨_,⟨_,⟨u₁,h₁,x,hx,rfl⟩,v₁,k₁,rfl⟩,_,⟨_,⟨u₂,h₂,y,hy,rfl⟩,v₂,k₂,rfl⟩,hz⟩ :=
    hu.translate ha' g
  exact ⟨x,hx,y,hy,hg.compare (p.fixed ha he hx) (p.fixed ha he hy) h₁ h₂ k₁ k₂ hz⟩

end
end CharTwo.AffineGroup.Flag.Data.RootLines
