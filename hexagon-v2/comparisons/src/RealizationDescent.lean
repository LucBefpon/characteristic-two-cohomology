import RealizationWords

/-! # Reduction to actual simple reflections on the integral lattice -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

theorem positive_node (h : a ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P))
    (hn : a ≠ 0) : ∃ i : Node d, 0 < Lattice.pair a (d.coroot i.val) := by
  by_contra! he
  have ht : ∀ b ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P), d.metric b a ≤ 0 := by
    intro b hb
    induction hb using AddSubmonoid.closure_induction with
    | zero => simp [metric]
    | mem b hb =>
      have hu := mul_nonpos_of_nonpos_of_nonneg (he ⟨b,hb⟩) (d.metric_nonneg b)
      change Lattice.pair a (d.coroot b) * d.metric b b ≤ 0 at hu
      rw [d.metric_pair (mem_simpleRoots.mp hb).1,d.metric_symm] at hu
      omega
    | add x y _ _ hx hy => rw [d.index_metric_add];exact add_nonpos hx hy
  exact (d.metric_pos hn).not_ge (ht a h)

theorem root_induction (hs : d.RootSupport) (hd : d.NoDouble) {P : F.P → Prop}
    (start : ∀ i : Node d, P i.val)
    (step : ∀ (i : Node d) b, b ∈ d.roots → d.rootReflection i.val b ∈ d.roots →
      P (d.rootReflection i.val b) → P b) (ha : a ∈ d.roots) : P a := by
  have aux (n : ℕ) (a : F.P) (ha : a ∈ d.roots) (hn : d.height a ≤ n) : P a := by
    induction n generalizing a with
    | zero => have := hs.positive _ ha;omega
    | succ n ih =>
      by_cases h : a ∈ simpleRoots d.roots
      · exact start ⟨a,h⟩
      have hc : a ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
        rw [← hs.positive.simple_closure (Finset.Subset.refl _)]
        exact AddSubmonoid.subset_closure ha
      obtain ⟨i,hi⟩ := positive_node hc ((d.positive _).mp ha).1
      have hr := hs.simple_reflects hd i.property ha (fun e => h (e ▸ i.property))
      refine step i a ha hr (ih _ hr ?_)
      rw [d.reflection_apply,height,sub_pair,smul_pair]
      change d.height a - Lattice.pair a (d.coroot i.val) * d.height i.val ≤ _
      rw [hs.height_simple hd i.property]
      omega
  exact aux (d.height a).toNat a ha (by omega)

theorem reflections_mem (hs : d.RootSupport) (hd : d.NoDouble)
    (S : Submonoid (Module.End ℤ F.P)) (h : ∀ i : Node d, d.rootReflection i.val ∈ S)
    (ha : a ∈ d.roots) : d.rootReflection a ∈ S := by
  refine root_induction (P := fun b => d.rootReflection b ∈ S) hs hd h ?_ ha
  intro i b hb hb' he
  have eq : d.rootReflection i.val * d.rootReflection (d.rootReflection i.val b) *
      d.rootReflection i.val = d.rootReflection b := by
    apply LinearMap.ext
    intro x
    have hp := (d.reflectionSymmetry _ (nodeRoot i)).pair hb hb' rfl x
    change Lattice.pair (d.rootReflection i.val x) _ = _ at hp
    have hi := (d.reflectionSymmetry _ (nodeRoot i)).square
    change ∀ y, d.rootReflection i.val (d.rootReflection i.val y) = y at hi
    rw [mul_apply_eq_comp,mul_apply_eq_comp,d.reflection_apply (d.rootReflection i.val b),hp,
      map_sub,map_smul,hi,hi,d.reflection_apply b]
  exact eq ▸ S.mul_mem (S.mul_mem (h i) he) (h i)

theorem cascade_mem (hs : d.RootSupport) (hd : d.NoDouble)
    (S : Submonoid (Module.End ℤ F.P)) (h : ∀ i : Node d, d.rootReflection i.val ∈ S) :
    d.cascadeAction ∈ S := by
  unfold cascadeAction actionList
  apply Submonoid.list_prod_mem
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  exact reflections_mem hs hd S h (d.recursion.subset a.property)

#print axioms root_induction
#print axioms cascade_mem
end PhaseTwo.Manuscript.Forms.Construction
