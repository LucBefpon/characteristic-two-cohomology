import CharTwo.VertexTorusProjection

/-!
# Nonorthogonal extremal lines

Consider the closed projective orbits in a simple rational action
and in the dual action. A simultaneous limit gives a pair of fixed
lines with nonzero pairing. Any other fixed line in the first orbit
is a normalizer translate of the first line of this pair.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r} {D : Set V}
    {E : Set (Module.Dual K V)}

structure ClosedOrbit (π : Action K (G.Point K) V) (D : Set V) : Prop where
  regular : Flag.RegularCoefficients π
  cone : Projective.Cone π D
  transitive : ∀ x ∈ D, x ≠ 0 → ∀ y ∈ D, y ≠ 0 → InOrbit π x y

theorem exists_orbit [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
    [Module.Finite K V] [Nontrivial V] (reg : Flag.RegularCoefficients π) :
    ∃ D : Set V, ClosedOrbit π D := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  have h : Projective.Cone π Set.univ :=
    ⟨fun _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _,⟨x,Set.mem_univ _,hx⟩⟩
  obtain ⟨D,_,hd,ht⟩ := h.closed_orbit reg
  exact ⟨D,reg,hd,ht⟩

def fixedLines (T : G.Torus r) (π : Action K (G.Point K) V) (D : Set V) : Set V :=
  {x | x ∈ D ∧ T.τ.range ≤ Projective.line π x}

theorem ClosedOrbit.spans (h : ClosedOrbit π D) (hs : SimpleAction π)
    (S : Submodule K V) (hS : D ⊆ S) : S = ⊤ := by
  obtain ⟨x,hx,hn⟩ := h.cone.nonempty
  apply hs.span hn
  intro g
  apply hS
  simpa only [one_smul] using h.cone.stable g 1 _ hx

theorem ClosedOrbit.nonorthogonal (h : ClosedOrbit (testDual π) E) (hs : SimpleAction π)
    {x : V} (hx : x ≠ 0) : ∃ e ∈ E, e x ≠ 0 := by
  obtain ⟨f,hf,hn⟩ := h.cone.nonempty
  by_contra! hz
  apply hn
  apply LinearMap.ker_eq_top.mp
  apply hs.span hx
  intro g
  have hm : testDual π g⁻¹ f ∈ E := by simpa only [one_smul] using h.cone.stable g⁻¹ 1 f hf
  simpa only [testDual_apply,inv_inv,LinearMap.mem_ker] using hz _ hm

theorem LimitProjection.paired [Infinite K] (P : LimitProjection T π)
    (h : ClosedOrbit π D) (k : ClosedOrbit (testDual π) E) (hs : SimpleAction π) :
    ∃ x ∈ T.fixedLines π D, ∃ e ∈ T.fixedLines (testDual π) E, e x ≠ 0 := by
  have hn : ∃ x ∈ D, P.p x ≠ 0 := by
    by_contra! hz
    exact P.ne (LinearMap.ker_eq_top.mp (h.spans hs _ fun x hx => LinearMap.mem_ker.mpr (hz _ hx)))
  obtain ⟨x,hx,hp⟩ := hn
  obtain ⟨e,he,hne⟩ := k.nonorthogonal hs hp
  refine ⟨P.p x,⟨h.cone.limit hx (P.limit x),?_⟩,e.comp P.p,
    ⟨k.cone.limit he (P.dual e),?_⟩,by rw [LinearMap.comp_apply,P.idem];exact hne⟩
  · intro t ht
    obtain ⟨c,hc,_⟩ := P.weight t ht
    exact ⟨c,hc x⟩
  intro t ht
  obtain ⟨c,_,hc⟩ := P.weight t⁻¹ (T.τ.range.inv_mem ht)
  refine ⟨c,LinearMap.ext fun y => ?_⟩
  rw [testDual_apply,LinearMap.comp_apply,hc,map_smul]
  rfl

theorem Adjust.paired_at [Infinite K] [Module.Finite K V] (adj : T.Adjust)
    (h : ClosedOrbit π D) (k : ClosedOrbit (testDual π) E) (hs : SimpleAction π)
    {y : V} (hy : y ∈ T.fixedLines π D) (hn : y ≠ 0) :
    ∃ e ∈ T.fixedLines (testDual π) E, e y ≠ 0 := by
  let : Nontrivial V := ⟨y,0,hn⟩
  obtain ⟨p⟩ := T.limitProjection h.regular
  obtain ⟨x,hx,e,he,he'⟩ := p.paired h k hs
  have hx' : x ≠ 0 := fun h => he' (by rw [h,map_zero])
  obtain ⟨g,hg,c,hc⟩ := adj.line h.regular hx.2 hy.2 hx' hn (h.transitive x hx.1 hx' y hy.1 hn)
  have hc' : c ≠ 0 := fun h => hn (by rw [hc,h,zero_smul])
  have hv : testDual π g e y ≠ 0 := by
    rw [testDual_apply,hc,map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
      one_apply_eq_self,map_smul,smul_eq_mul]
    exact mul_ne_zero hc' he'
  have hw : testDual π g e ≠ 0 := fun hh => hv (by rw [hh];rfl)
  refine ⟨testDual π g e,⟨?_,?_⟩,hv⟩
  · simpa only [one_smul] using k.cone.stable g 1 _ he.1
  intro t ht
  exact (Projective.line_conjugate (π := testDual π) (g := g) (x := e) (c := 1) hw
    (one_smul _ _).symm t).mpr (he.2 ((Subgroup.mem_normalizer_iff''.mp hg t).mp ht))

theorem Adjust.fixed_line_borel [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
    [Module.Finite K V] (adj : T.Adjust) (h : ClosedOrbit π D)
    {y : V} (hy : y ∈ T.fixedLines π D) (hn : y ≠ 0) :
    ∃ B : Subgroup (G.Point K), G.Borel B ∧ T.τ.range ≤ B ∧ B ≤ Projective.line π y := by
  obtain ⟨B,hB,ht⟩ := T.solvable_range.in_borel
  obtain ⟨x,hx,hx',hb⟩ := hB.1.fixed h.regular h.cone
  obtain ⟨g,hg,c,hc⟩ := adj.line h.regular (fun b hh => hb b (ht hh)) hy.2 hx' hn
    (h.transitive x hx hx' y hy.1 hn)
  refine ⟨_,hB.transport g,fun t ht' => ?_,fun b hb' => ?_⟩
  · rw [Subgroup.mem_comap,conjugate_at]
    exact ht ((Subgroup.mem_normalizer_iff''.mp hg t).mp ht')
  rw [Subgroup.mem_comap,conjugate_at] at hb'
  exact (Projective.line_conjugate hn hc b).mpr (hb _ hb')

end CharTwo.AffineGroup.Torus
