import CharTwo.LocalTorusLowest

/-!
# Returning from the lowest component to the positive product

A normalizer conjugate of the opposite product has dense orbit
at the minimum line, because the stabilizer there contains the
corresponding conjugate of the first product. The conjugate of the
opposite product lies in the original cell. In that cell the positive
and negative height inequalities force the negative factor to act
by a scalar on the given line.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol CharTwo.Lattice
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {D : Set V} {B : Subgroup (G.Point K)}
    {η i : Lattice r} {x : V} (s : T.testWeights.Split π)

theorem lowest_returns (h : T.StructureCriteria) (red : G.Reductive)
    (hr : T.RegularLine η) (ho : T.Orders s η)
    (hB : G.Borel B) (hp : T.half η ≤ B)
    (hd : LineOrbit π D) (hx : x ∈ D) (hn : x ≠ 0)
    (hi : s.proj i x ≠ 0) (hm : T.Floor s η x i) :
    ∃ b ∈ T.half η, ∃ c : K, x = c • π b (s.proj i x) := by
  let := red.domain
  let z := s.proj i x
  let C := neutral (Projective.line π z)
  have hz : z ∈ D := hd.cone.limit hx (T.lowest_limit s ho hi hm)
  have hw : z ∈ T.testWeights.eig π i := s.weight_proj _ _
  have ht : T.τ.range ≤ Projective.line π z := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,T.test_eig_iff.mp hw t⟩
  have htc : T.τ.range ≤ C := subset_neutral ht T.connected_points T.τ.range.one_mem
  obtain ⟨n,hN,hc⟩ := h.conjugacy C B (hd.borel hz hi) hB htc ((T.torus_half _).trans hp)
  let Q := T.half (-η)
  let H := Q.comap (conjugate n).point
  have hH : G.SolvableConnected H := (T.half_solvable (-η)).conjugated n
  have hth : T.τ.range ≤ H := by
    intro t ht'
    rw [Subgroup.mem_comap,conjugate_at]
    exact T.torus_half _ ((hN t).mp ht')
  have hq (q : G.Point K) (hq' : q ∈ Q) : n*q*n⁻¹ ∈ H := by
    rw [Subgroup.mem_comap,conjugate_at]
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hq'
  have hp' (p : G.Point K) (h' : p ∈ T.half η) : n*p*n⁻¹ ∈ Projective.line π z := by
    apply neutral_le _ ((hc _).mpr _)
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hp h'
  have hf : G.AllDirections ((Q : Set (G.Point K)) * (T.half η : Set (G.Point K))) := by
    have hh := T.cell_directions h.self (T.reverse_regular hr) red
    rwa [cell,neg_neg] at hh
  have ha := cell_orbit_dense hd.regular hf n hq hp'
  obtain ⟨g,hg,c,he⟩ := cell_orbit_access hd.regular hH.2.1 hH.1 ha
    (hd.transitive z hz hi x hx hn) (T.lowest_in_subgroup s ho hi hm hth)
  have hm' : n⁻¹*g*n ∈ T.half (-η) := by
    rwa [Subgroup.mem_comap,conjugate_at] at hg
  have hg' := T.cell_conjugate h.self hr red hN hm'
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at hg'
  exact T.lowest_cell s hd.regular hm hw hg' he

end
end CharTwo.AffineGroup.Torus
