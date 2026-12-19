import CharTwo.LocalLeviBorel
import CharTwo.LocalHullTransfer

/-!
# A flag of the closed perpendicular group

The selected torus is maximal because no further zero weight
occurs in the tangent image. The solvable halves are opposite
Borels by the ambient maximality result.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a : F.P}

namespace Hull
variable (H : Subgroup (G.Point K)) (T : G.Torus r) (ht : T.τ.range ≤ H)

def torusMap (ht : T.τ.range ≤ H) : TorusPoints K r →* (scheme H).Point K where
  toFun t := member H (ht ⟨t,rfl⟩)
  map_one' := point_inj H (by rw [incl_member,map_one,map_one])
  map_mul' x y := point_inj H (by rw [map_mul (incl H).point,incl_member,incl_member,incl_member,map_mul])

theorem torusMap_apply (t : TorusPoints K r) : embed H (torusMap H T ht t) = T.τ t := rfl

theorem torusMap_range : (torusMap H T ht).range = pre H T.τ.range := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  rintro ⟨t,he⟩
  exact ⟨t,point_inj H he⟩

def torus (ht : T.τ.range ≤ H) : (scheme H).Torus r where
  τ := torusMap H T ht
  closed := by rw [torusMap_range]; exact preimage_closed H T.closed
  regular := by
    intro a
    obtain ⟨a,rfl⟩ := onto H a
    exact T.regular a
  coordinates := by
    intro i
    obtain ⟨a,ha⟩ := T.coordinates i
    exact ⟨π H a,ha⟩

theorem torus_range : (torus H T ht).τ.range = pre H T.τ.range := torusMap_range H T ht

theorem torus_weight {b : Lattice r} {v : (scheme H).lie} :
    (torus H T ht).Weight b v ↔ T.Weight b ((incl H).tangent v) := by
  constructor
  · intro hw t
    change localAd ((incl H).point ((torus H T ht).τ t)) _ = _
    rw [← Hom.adjoint_map,hw,map_smul]
  intro hw t
  apply (incl H).inj_tangent (onto H)
  rw [Hom.adjoint_map,map_smul]
  exact hw t

end Hull

namespace Flag.Data.LeviInput
variable (L : LeviInput p a)

abbrev D := Hull.scheme L.subgroup
abbrev i := Hull.incl L.subgroup
abbrev torusChart := Hull.torus L.subgroup L.S L.torus_sub
abbrev piece (e : Bool) := Hull.pre L.subgroup (L.half e)

theorem incl_torus (t : TorusPoints K L.rank) : L.i.point (L.torusChart.τ t) = L.S.τ t := rfl

theorem incl_piece (e : Bool) : (L.piece e).map L.i.point = L.half e :=
  Hull.map_pre _ (L.half_sub e)

theorem incl_in (x : L.D.Point K) : L.i.point x ∈ L.subgroup := by
  exact (Hull.rational _ L.closed).le ⟨x,rfl⟩

theorem self_centralizing [Infinite K] [CharP K 2] [Algebra.FiniteType K A]
    (ht : F.T.SelfCentralizing) : L.torusChart.SelfCentralizing := by
  intro x hx
  have hw := (Hull.torus_weight _ _ L.torus_sub).mp hx
  have hv : L.i.tangent x ∈ subgroupLie L.subgroup := by
    rw [← Hull.tangent]
    exact ⟨x,rfl⟩
  apply (Hull.tangent_iff _ _ _).mp
  rw [Hull.torus_range,Hull.map_pre _ L.torus_sub]
  exact L.zero_weight ht hv hw

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem torus_maximal (ht : F.T.SelfCentralizing) : L.torusChart.Maximal := by
  intro l Q hq
  apply le_antisymm _ hq
  apply Q.connected_points.generate
  intro v hv
  have hm : L.torusChart.Weight 0 v := by
    intro t
    obtain ⟨s,hs⟩ := hq (show L.torusChart.τ t ∈ L.torusChart.τ.range from ⟨t,rfl⟩)
    rw [← hs,Q.tangent_weight_zero hv,character_zero,character_zero]
  exact L.torusChart.velocity (le_inf hq le_rfl) (L.self_centralizing ht _ hm)

theorem borel (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble) (h : p.RootSpaces) (e : Bool) :
    L.D.Borel (L.piece e) := by
  constructor
  · apply (Hull.solvable_iff _ _).mp
    rw [L.incl_piece]
    exact L.solvable e
  intro J hs hj
  apply Subgroup.map_injective (Hull.point_inj L.subgroup)
  have hs' := (Hull.solvable_iff L.subgroup J).mpr hs
  have hj' := Subgroup.map_mono (f := L.i.point) hj
  rw [L.incl_piece] at hj' ⊢
  exact L.maximal h hf r hr hs' (fun _ hx => by
    obtain ⟨x,_,rfl⟩ := hx
    exact L.incl_in x) e hj'

def flag (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble) (h : p.RootSpaces) : L.D.Flag where
  rank := L.rank
  T := L.torusChart
  maximal := L.torus_maximal r.central
  plus := L.piece true
  minus := L.piece false
  positive := L.borel hf r hr h true
  negative := L.borel hf r hr h false
  opposite := by
    rw [Hull.torus_range,← L.opposite]
    exact (Subgroup.comap_inf _ _ _).symm

end Flag.Data.LeviInput
end
end CharTwo.AffineGroup
