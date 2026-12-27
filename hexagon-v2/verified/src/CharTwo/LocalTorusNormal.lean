import CharTwo.LocalRadicalReduction
import CharTwo.SymbolRankOneGauss
import CharTwo.MinorDescent

/-!
# A torus times a normal unipotent subgroup

The product is a closed connected subgroup. Its unipotent elements
come from the unipotent factor. If its tangent space contains a root
direction, the associated parameter lies in that factor.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped Pointwise
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}
    {H J : Subgroup (G.Point K)} {r : ℕ} {v : G.lie}

theorem Hull.normal_ad (hn : H.Normal) (hv : v ∈ subgroupLie H) (g : G.Point K) :
    localAd g v ∈ subgroupLie H := by
  intro a ha
  rw [localAd,Hom.tangent_apply]
  apply hv
  intro y hy
  rw [← Hom.point_eval,conjugate_at,inv_inv]
  exact ha _ (hn.conj_mem _ hy _)

theorem Hull.lie_le (h : H ≤ J) : subgroupLie H ≤ subgroupLie J :=
  fun _ hv a ha => hv a (fun y hy => ha y (h hy))

variable [CharP K 2]

theorem Torus.unipotent_sup (T : G.Torus r) (hn : H.Normal) (hu : G.Unipotent H)
    {x : G.Point K} (hx : x ∈ unipotents (T.τ.range ⊔ H)) : x ∈ H := by
  obtain ⟨hx,n,he⟩ := hx
  obtain ⟨t,ht,u,hu',rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  let q := QuotientGroup.mk' H
  have hq : q u = 1 := (QuotientGroup.eq_one_iff u).mpr hu'
  have ht' : t^(2^n : ℕ) ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    simpa only [map_pow,map_mul,hq,mul_one,map_one] using congrArg q he
  have ht'' := T.no_unipotent (T.τ.range.pow_mem ht _) (hu _ ht')
  rw [T.no_unipotent ht ⟨n,ht''⟩,one_mul]
  exact hu'

variable [IsAlgClosed K] [Algebra.FiniteType K A]

omit [CharP K 2] in
theorem Hull.sup_closed (hn : H.Normal) (hh : G.Closed (H : Set (G.Point K)))
    (hc : G.Connected (H : Set (G.Point K))) (hj : G.Closed (J : Set (G.Point K)))
    (hk : G.Connected (J : Set (G.Point K))) :
    G.Closed ((J ⊔ H : Subgroup (G.Point K)) : Set (G.Point K)) := by
  apply closed_of_parametrized _ (connected_sup hk hc)
  have he : ((J ⊔ H : Subgroup (G.Point K)) : Set (G.Point K)) =
      (J : Set (G.Point K)) * (H : Set (G.Point K)) := Set.ext fun _ =>
    Subgroup.mem_sup_of_normal_right
  rw [he]
  exact hj.parametrized.mul hh.parametrized

theorem Flag.Data.RootSupport.parameter_mem (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) (ht : F.T.τ.range ≤ J) (hc : G.Connected (J : Set (G.Point K)))
    (hj : G.Closed (J : Set (G.Point K))) (q : F.Parameter a)
    (hv : q.vector ∈ subgroupLie J) (x : K) : q.u x ∈ J := by
  obtain ⟨p,hp,hm⟩ := hs.parameter hr ha ht hc hj hv q.vector_weight
  rw [← p.unique q hs hr ha hp]
  exact hm x

namespace Flag.Data.RootRank
variable (h : d.RootRank) (hr : d.NoDouble)
    (hn : H.Normal) (hh : G.Closed (H : Set (G.Point K)))
    (hc : G.Connected (H : Set (G.Point K))) (hu : G.Unipotent H)

include h hr hn hh hc hu

theorem sup_weight (ha : a ∈ d.signedRoots) (hv : v ∈ subgroupLie (F.T.τ.range ⊔ H))
    (hw : F.T.Weight a v) : v ∈ subgroupLie H := by
  obtain ⟨p,hp,hm⟩ := h.support.parameter hr ha le_sup_left
    (Hull.connected_sup F.T.connected_points hc)
    (Hull.sup_closed hn hh hc F.T.closed F.T.connected_points) hv hw
  rw [← hp]
  exact p.vector_in (fun x => F.T.unipotent_sup hn hu (p.unipotent hm x))

theorem normal_line (ha : a ∈ d.signedRoots) (hv : v ∈ subgroupLie H)
    (hw : F.T.Weight a v) (hv' : v ≠ 0) (q : F.Parameter a) (x : K) : q.u x ∈ H := by
  obtain ⟨c,he⟩ := h.spans (d.signedRoot_ne ⟨_,ha⟩) hw hv' q.vector_weight
  have hq : q.vector ∈ subgroupLie (F.T.τ.range ⊔ H) := by
    rw [he]
    exact Hull.lie_le le_sup_right ((subgroupLie H).smul_mem c hv)
  exact F.T.unipotent_sup hn hu (q.unipotent (h.support.parameter_mem hr ha le_sup_left
    (Hull.connected_sup F.T.connected_points hc)
    (Hull.sup_closed hn hh hc F.T.closed F.T.connected_points) q hq) x)

end Flag.Data.RootRank
end
end CharTwo.AffineGroup
