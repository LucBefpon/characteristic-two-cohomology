import CharTwo.LocalLeviSwitch
import CharTwo.LocalFlatPlacement

/-!
# The reductive perpendicular subgroup for arbitrary central forms

The construction uses the actual closed affine subgroup, its flag,
the embedded positive roots, a longest representative and the
perpendicular cascade. The ambient tangent range is exactly the
flat subspace used in the residual cohomology calculation.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a : F.P} (L : LeviInput p a) (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble)
    (h : p.RootSpaces)

theorem longest : ∃ w : Lattice L.rank ≃ₗ[ℤ] Lattice L.rank,
    (L.flag hf r hr h).Longest w := by
  obtain ⟨C,hc⟩ := L.cascade h.support.positive
  obtain ⟨B,hb,_,_⟩ := L.restriction.cascade hc
  obtain ⟨n,w,hn,hw⟩ := L.joint_action hf r hr h hb.subset (orthogonal hb)
  refine ⟨w,n,?_,hw⟩
  intro g
  change L.i.point g ∈ L.half true ↔ L.i.point (n⁻¹*g*n) ∈ L.half false
  rw [map_mul,map_mul,map_inv]
  exact L.interchanges h hb hn (L.incl_in n) (L.i.point g)

def data : (L.flag hf r hr h).Data where
  roots := L.roots
  positive := L.positive hf r hr h
  coroot := L.y
  reflection := L.reflection hf r hr h
  w₀ := (L.longest hf r hr h).choose
  longest := (L.longest hf r hr h).choose_spec
  cascade := (L.cascade h.support.positive).choose
  recursion := (L.cascade h.support.positive).choose_spec

include h in
theorem tangent_range (ht : F.T.SelfCentralizing) : L.i.tangent.range = d.flatSpace a :=
  (Hull.tangent _).trans (L.lie h ht)

include h in
theorem rank_eq (ht : F.T.SelfCentralizing) :
    Module.finrank K L.D.lie = L.rank + 2 * (d.perp d.roots a).card := by
  rw [← LinearMap.finrank_range_of_inj (L.i.inj_tangent (Hull.onto _)),
    L.tangent_range h ht,h.flat_rank,← L.tangent,L.S.lie_rank]

theorem rootRank : (L.data hf r hr h).RootRank := by
  change Module.finrank K L.D.lie ≤ L.rank + (L.roots ∪ L.roots.image (fun x => -x)).card
  rw [L.signed_card h.support.signed,L.rank_eq h r.central]

theorem reduced : (L.data hf r hr h).NoDouble := L.no_double hr

include hf r hr h in
theorem reductive : L.D.Reductive := by
  let := Hull.domain L.subgroup L.connected
  exact (L.rootRank hf r hr h).reductive (L.reduced hf r hr h)

include hf r hr h in
theorem placement : Nonempty (d.FlatPlacement a) :=
  ⟨{ B := Hull.Coord L.subgroup
     H := L.D
     red := L.reductive hf r hr h
     E := L.flag hf r hr h
     e := L.data hf r hr h
     rank := L.rootRank hf r hr h
     reduced := L.reduced hf r hr h
     incl := L.i
     closed := Hull.onto L.subgroup
     space := L.tangent_range h r.central
     restrict := L.restrict
     roots := L.restriction }⟩

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
