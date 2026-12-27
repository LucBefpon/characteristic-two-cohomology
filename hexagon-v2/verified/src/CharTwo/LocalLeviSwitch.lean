import CharTwo.LocalLeviWeyl

/-!
# Switching the opposite halves by the perpendicular cascade

Every nonzero integral multiple in the direction of a positive
perpendicular root has the same sign if it occurs. The equivariant
curve lemma then puts conjugated parameters inside the required half.
This is applied in both directions for the normalizer representative.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} {C : Finset F.P} (L : LeviInput p a) (h : p.RootSpaces)

include h

theorem generated (e : Bool) (hb : b ∈ d.perp d.roots a) (n : ℕ) (hn : 0 < n) :
    Path.Generated F (L.half e) ((n : ℤ) • signed e b) := by
  let i := (n : ℤ) • b
  have he : (n : ℤ) • signed e b = signed e i := by
    cases e
    · exact smul_neg _ _
    · rfl
  rw [he]
  intro v hv hw
  have hh : 0 < d.height i := by
    change 0 < Lattice.pair ((n : ℤ) • b) d.twiceRho
    rw [smul_pair]
    exact mul_pos (by omega) (h.support.positive b (Finset.mem_filter.mp hb).1)
  have hn' : i ≠ 0 := fun he => by rw [he,d.height_zero] at hh; exact lt_irrefl _ hh
  have hp : i ∈ d.roots ∨ -i ∈ d.roots := by
    cases e
    · have ht := h.support (-i) (neg_ne_zero.mpr hn') v hv hw
      rw [neg_neg] at ht
      exact ht.symm
    exact h.support i hn' v hv hw
  have hroot := hp.resolve_right (fun hm => by
    have ht := h.support.positive _ hm
    have he : d.height (-i) = -d.height i := neg_pair _ _
    omega)
  have hi : i ∈ d.perp d.roots a := Finset.mem_filter.mpr ⟨hroot,by
    rw [show i = _ from rfl,smul_pair,(Finset.mem_filter.mp hb).2,mul_zero]⟩
  obtain ⟨c,hc⟩ := line_spans h e hi hw
  exact ⟨line p e i hi,c,L.line_half e hi,hc⟩

theorem flip_weight (hc : Cascade d.coroot (d.perp d.roots a) C)
    (e : Bool) (hb : b ∈ d.perp d.roots a) :
    ∃ c ∈ d.perp d.roots a, signed (!e) c = d.actionSet C (signed e b) := by
  have ht := (h.support.signed.perp a).reflectSum_negative (Finset.filter_subset _ _) hc hb
  refine ⟨-d.actionSet C b,ht,?_⟩
  cases e
  · exact (map_neg _ _).symm
  · exact neg_neg _

variable (hc : Cascade d.coroot (d.perp d.roots a) C)
    {n : G.Point K} (hn : F.Implements n (d.actionSet C))
include hc hn

theorem moved (e : Bool) (hb : b ∈ d.perp d.roots a) (x : K) :
    n⁻¹ * (line p e b hb).u x * n ∈ L.half (!e) := by
  have hi := hn.inv_of_involution (orthogonal hc).involution
  obtain ⟨c,hc',he⟩ := flip_weight h hc e hb
  have hw := (line p e b hb).moved_scaled n⁻¹ hi
  rw [← he] at hw
  have hz := d.signedRoot_ne ⟨_,signed_mem (!e) (Finset.mem_filter.mp hc').1⟩
  have hm := hw.into (L.half (!e)) h.support hz (L.generated h (!e) hc') x
  rwa [Parameter.moved_at,inv_inv] at hm

theorem switch (hs : n ∈ L.subgroup) (e : Bool) (g : G.Point K) (hg : g ∈ L.half e) :
    n⁻¹*g*n ∈ L.half (!e) := by
  let J := (L.half (!e)).comap (conjugate n).point
  have he (x : G.Point K) : x ∈ J ↔ n⁻¹*x*n ∈ L.half (!e) := by
    rw [show J = _ from rfl,Subgroup.mem_comap,conjugate_at]
  have hc' : G.Closed (J : Set (G.Point K)) := (L.half_closed (!e)).pull _
  apply (he g).mp
  apply L.half_le e hc' _ _ hg
  · intro x hx
    apply (he x).mpr
    apply L.torus_half
    apply L.points
    · obtain ⟨t,rfl⟩ := L.torus_le hx
      obtain ⟨s,hs,_⟩ := hn t
      exact ⟨s,hs.symm⟩
    exact L.value (L.subgroup.mul_mem
      (L.subgroup.mul_mem (L.subgroup.inv_mem hs) (L.torus_sub hx)) hs)
  · exact fun _ hb x => (he _).mpr (L.moved h hc hn e hb x)

theorem interchanges (hs : n ∈ L.subgroup) (g : G.Point K) :
    g ∈ L.half true ↔ n⁻¹*g*n ∈ L.half false := by
  refine ⟨L.switch h hc hn hs true g,fun hg => ?_⟩
  have hm := L.switch h hc (hn.inv_of_involution (orthogonal hc).involution)
    (L.subgroup.inv_mem hs) false _ hg
  simpa only [inv_inv,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right,Bool.not_false] using hm

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
