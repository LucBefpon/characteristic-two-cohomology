import CharTwo.LocalTorusHyperplane

/-!
# No negative contraction in a Borel containing the positive product

For any torus-fixed line of the projective orbit, take the lowest
component after translation by an element of the intersection.
It lies in the same solvable orbit, so its index must be unchanged.
The opposite contraction then fixes the line. Detection on all Borel
subgroups containing the torus makes the intersection trivial.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {D : Set V} {B : Subgroup (G.Point K)}
    {η : Lattice r} {g : G.Point K} (s : T.testWeights.Split π)
    (h : T.StructureCriteria) (red : G.Reductive) (hr : T.RegularLine η)
    (ho : T.Orders s η) (hB : G.Borel B) (hp : T.half η ≤ B)
    (hd : LineOrbit π D)
include h red hr ho hB hp hd

theorem negative_fixes {y : V} (hy : y ∈ D) (hn : y ≠ 0)
    (ht : T.τ.range ≤ Projective.line π y) (hg : g ∈ B) (hu : g ∈ T.rising (-η)) :
    π g y = y := by
  let := hd.finite
  obtain ⟨i,hi⟩ := T.line_eigen s hn ht
  have hw : y ∈ T.testWeights.eig π i := T.test_eig_iff.mpr hi
  obtain ⟨j,hj,hm⟩ := T.floor_exists s (action_nonzero π hn g) η
  obtain ⟨b,hb,c,he⟩ := T.lowest_returns s h red hr ho hB hp hd
    (by simpa only [one_smul] using hd.cone.stable g 1 _ hy)
    (action_nonzero π hn g) hj hm
  have heq := T.one_orbit_index s hB.1 ((T.torus_half _).trans hp) hd.regular hn hw hg
    (hp hb) c he
  subst j
  apply sub_eq_zero.mp
  apply s.zero_of_proj
  intro k
  rcases lt_or_ge (Lattice.pair k η) (Lattice.pair i η) with hl|hl
  · rw [map_sub,hm _ hl,s.proj_other (fun e => hl.ne (congrArg
      (fun a => Lattice.pair a η) e)) hw,sub_self]
  exact T.rising_strict s hd.regular hu hw (by rw [reverse_pair,reverse_pair];omega)

theorem negative_trivial (hg : g ∈ B) (hu : g ∈ T.rising (-η)) : g = 1 := by
  let S := B ⊓ T.rising (-η)
  have ht := (T.torus_half _).trans hp
  have hS : G.Connected (S : Set (G.Point K)) := by
    apply T.contracted_connected S.one_mem _ (show S ≤ T.rising (-η) from inf_le_right)
    intro t ht' x hx
    exact ⟨B.mul_mem (B.mul_mem (ht ht') hx.1) (B.inv_mem (ht ht')),
      T.rising_normal _ _ ht' _ hx.2⟩
  apply h.detects S hS S.one_mem (fun _ hx => T.rising_unipotent hx.2) _ g ⟨hg,hu⟩
  intro C hc htc
  obtain ⟨y,hy,hn,hc'⟩ := hd.fixed hc.1
  have he := hc.neutral_eq (hd.regular.line_closed hn) (hd.solvable y hy hn) hc'
  rw [← he]
  apply subset_neutral _ hS S.one_mem
  intro x hx
  exact ⟨1,by rw [T.negative_fixes s h red hr ho hB hp hd hy hn (htc.trans hc') hx.1 hx.2,
    one_smul]⟩

theorem negative_in_torus (hg : g ∈ B) (hq : g ∈ T.half (-η)) : g ∈ T.τ.range := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hq
  have hm := (B.mul_mem_cancel_left (hp (T.torus_half η ht))).mp hg
  rw [T.negative_trivial s h red hr ho hB hp hd hm hu,mul_one]
  exact ht

end
end CharTwo.AffineGroup.Torus
