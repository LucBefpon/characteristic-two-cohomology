import CharTwo.VertexTorusExtremal

/-!
# Projection on the coordinates fixed by the torus

The common zero locus of the torus-fixed dual lines cannot contain a
nonzero point of the closed orbit. Otherwise it would contain a fixed
line by the fixed point theorem. In a fiber the nonzero points avoid
one hyperplane. Connected families in a fiber are therefore constant
when the coordinates themselves are fixed.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r} {D : Set V}
    {E Z : Set (Module.Dual K V)}

theorem closed_slice (h : Projective.Closed K D)
    (Z : Set (Module.Dual K V)) (p : Module.Dual K V → Module.Dual K V) :
    Projective.Closed K {x | x ∈ D ∧ ∀ e ∈ Z, p e x = 0} := by
  intro x hx
  exact ⟨h.hull_subset (D := {x | x ∈ D ∧ ∀ e ∈ Z, p e x = 0}) (fun _ h => h.1) hx,fun e he =>
    hx (Projective.coord (p e)) (Projective.mem_vanish.mpr (fun _ h => h.2 e he))⟩

theorem Adjust.coordinates [IsAlgClosed K] [Algebra.FiniteType K A]
    [Module.Finite K V] (adj : T.Adjust)
    (h : ClosedOrbit π D) (k : ClosedOrbit (testDual π) E) (hs : SimpleAction π)
    {y : V} (hy : y ∈ D) (hn : y ≠ 0) :
    ∃ e ∈ T.fixedLines (testDual π) E, e y ≠ 0 := by
  by_contra! hz
  let Z := T.fixedLines (testDual π) E
  let B := {x | x ∈ D ∧ ∀ e ∈ Z, e x = 0}
  have hB : Projective.Cone (π.comp T.τ.range.subtype) B := by
    refine ⟨closed_slice h.cone.closed Z id,?_,y,⟨hy,hz⟩,hn⟩
    intro g c x hx
    refine ⟨h.cone.stable g.val c x hx.1,fun e he => ?_⟩
    obtain ⟨d,hd⟩ := he.2 (T.τ.range.inv_mem g.property)
    have hv := LinearMap.congr_fun hd x
    rw [testDual_apply,inv_inv,LinearMap.smul_apply,hx.2 e he,smul_zero] at hv
    change e (c • π g.val x) = _
    rw [map_smul,hv,smul_zero]
  obtain ⟨x,hx,hx',ht⟩ := T.solvable_range.fixed_on (h.regular.onSubgroup _) hB
  obtain ⟨e,he,hne⟩ := adj.paired_at h k hs ⟨hx.1,fun t ht' => ht ⟨t,ht'⟩⟩ hx'
  exact hne (hx.2 e he)

def coordinateGroup (π : Action K (G.Point K) V) (Z : Set (Module.Dual K V)) :
    Subgroup (G.Point K) where
  carrier := {g | ∀ e ∈ Z, ∀ x, e (π g x) = e x}
  one_mem' e _ x := by rw [map_one,one_apply_eq_self]
  mul_mem' hg hh e he x := by rw [map_mul,mul_apply_eq_comp,hg e he,hh e he]
  inv_mem' := by
    intro g hg e he x
    have h := hg e he (π g⁻¹ x)
    rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,eq_comm] at h

theorem coordinateGroup_closed (reg : Flag.RegularCoefficients π) (Z : Set (Module.Dual K V)) :
    G.Closed (coordinateGroup π Z : Set (G.Point K)) := by
  apply closed_of_test
  intro g hg e he x
  obtain ⟨a,ha⟩ := reg e x
  rw [← ha]
  apply sub_eq_zero.mp
  rw [← Algebra.algebraMap_self_apply (e x),← AlgHom.commutes g.eval (e x),← map_sub]
  apply hg
  intro b hb
  rw [map_sub,ha,AlgHom.commutes,Algebra.algebraMap_self_apply,hb e he,sub_self]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Module.Finite K V]

theorem coordinateGroup_fixes (h : ClosedOrbit π D)
    (he : ∀ y ∈ D, y ≠ 0 → ∃ e ∈ Z, e y ≠ 0)
    {x : V} (hx : x ∈ D) (hn : x ≠ 0) {g : G.Point K} (hg : g ∈ neutral (coordinateGroup π Z)) :
    π g x = x := by
  obtain ⟨e,heZ,hex⟩ := he x hx hn
  let p (f : Module.Dual K V) : Module.Dual K V := (e x) • f - (f x) • e
  let C := {y | y ∈ D ∧ ∀ f ∈ Z, p f y = 0}
  have hC : Projective.Closed K C := closed_slice h.cone.closed Z p
  have ht (y : V) (hy : y ∈ C) (hz : e y = 0) : y = 0 := by
    by_contra hm
    obtain ⟨f,hf,hf'⟩ := he y hy.1 hm
    have h' := hy.2 _ hf
    rw [show p f = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      hz,smul_zero,sub_zero,smul_eq_mul] at h'
    exact mul_ne_zero hex hf' h'
  let B := neutral (coordinateGroup π Z)
  have hz (b : B) (c : K) : c • π b.val x ∈ C := by
    have hb := neutral_le _ b.property
    refine ⟨h.cone.stable _ _ _ hx,fun f hf => ?_⟩
    rw [show p f = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul,map_smul,hb e heZ,hb f hf]
    simp only [smul_eq_mul]
    ring
  have hn' : π (1 : B).val x ≠ 0 := action_nonzero _ hn _
  obtain ⟨c,hc⟩ := (neutral_connected _).proportional
    (neutral_closed (coordinateGroup_closed h.regular Z)) (h.regular.onSubgroup B x) hC hz ht
    hn' ⟨g,hg⟩
  change π g x = c • π 1 x at hc
  rw [map_one,one_apply_eq_self] at hc
  have hv := neutral_le _ hg e heZ x
  rw [hc,map_smul,smul_eq_mul] at hv
  have hc' : c = 1 := mul_right_cancel₀ hex (hv.trans (one_mul _).symm)
  rw [hc,hc',one_smul]

end CharTwo.AffineGroup.Torus
