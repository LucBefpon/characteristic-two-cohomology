import PhaseTwo.ManuscriptOppositionLines

/-!
# The opposite contraction meets the Borel trivially

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

variable [IsAlgClosed K] [Algebra.FiniteType K A] {p : ℕ} [Fact p.Prime] [CharP K p]
    (T : G.Torus r) {D : Set V} {B : Subgroup (G.Point K)}
    {η : Lattice r} {g : G.Point K} (s : T.testWeights.Split π)
    (h : Criteria p T) (hr : T.RegularLine η)
    (ho : T.Orders s η) (hB : G.Borel B) (hp : T.half η ≤ B)
    (hd : LineOrbit π D)
include h hr ho hB hp hd

theorem negative_fixes {y : V} (hy : y ∈ D) (hn : y ≠ 0)
    (ht : T.τ.range ≤ Projective.line π y) (hg : g ∈ B) (hu : g ∈ T.rising (-η)) :
    π g y = y := by
  let := hd.finite
  obtain ⟨i,hi⟩ := T.line_eigen s hn ht
  have hw : y ∈ T.testWeights.eig π i := T.test_eig_iff.mpr hi
  obtain ⟨j,hj,hm⟩ := T.floor_exists s (action_nonzero π hn g) η
  obtain ⟨b,hb,c,he⟩ := lowest_returns T s h hr ho hB hp hd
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
  apply h.detects S hS S.one_mem (fun _ hx => CrossSection.Flags.rising_power p hx.2) _ g ⟨hg,hu⟩
  intro C hc htc
  obtain ⟨y,hy,hn,hc'⟩ := hd.fixed hc.1
  have he := hc.neutral_eq (hd.regular.line_closed hn) (hd.solvable y hy hn) hc'
  rw [← he]
  apply subset_neutral _ hS S.one_mem
  intro x hx
  exact ⟨1,by rw [negative_fixes T s h hr ho hB hp hd hy hn (htc.trans hc') hx.1 hx.2,
    one_smul]⟩

theorem negative_in_torus (hg : g ∈ B) (hq : g ∈ T.half (-η)) : g ∈ T.τ.range := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hq
  have hm := (B.mul_mem_cancel_left (hp (T.torus_half η ht))).mp hg
  rw [negative_trivial T s h hr ho hB hp hd hm hu,mul_one]
  exact ht

end
end PhaseTwo.ManuscriptOpposition
