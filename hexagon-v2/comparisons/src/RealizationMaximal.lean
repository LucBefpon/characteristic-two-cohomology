import RealizationProduct

/-! # A dense opposite product forces the torus to be self-centralizing on points -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Polynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {r : ℕ} {T : H.Torus r} {η : Lattice r} {g x : H.Point L}

theorem flow_of_commutes (hg : g ∈ Subgroup.centralizer (T.τ.range : Set (H.Point L)))
    (η : Lattice r) (z : Lˣ) : T.flow η z g = g := by
  rw [T.flow_eq,Subgroup.mem_centralizer_iff.mp hg _ ⟨cocharacter η z,rfl⟩,mul_inv_cancel_right]

theorem half_normalized (hg : g ∈ Subgroup.centralizer (T.τ.range : Set (H.Point L)))
    (hx : x ∈ T.half η) : g*x*g⁻¹ ∈ T.half η := by
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hx
  rw [← mul_assoc,← Subgroup.mem_centralizer_iff.mp hg t ht,mul_assoc,mul_assoc]
  refine (T.half η).mul_mem (T.torus_half _ ht) (T.rising_half _ ?_)
  intro a
  obtain ⟨p,hp,he⟩ := (show T.Collapses η u from hu) ((conjugate g⁻¹).pull a)
  refine ⟨p,hp.trans (Hom.counit _ _),fun z => ?_⟩
  rw [he,← Hom.point_eval,conjugate_at,inv_inv,map_mul,map_mul,map_inv,flow_of_commutes hg,mul_assoc]

theorem two_limits [Infinite L] (hx : x ∈ T.half η) (h : x*g ∈ T.half (-η))
    (hg : g ∈ Subgroup.centralizer (T.τ.range : Set (H.Point L))) : x ∈ T.τ.range := by
  obtain ⟨u,hu,hp⟩ := T.half_limit hx
  obtain ⟨_,_,hq⟩ := T.half_limit h
  have he : x = u := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨p,hp,ep⟩ := hp a
    obtain ⟨q,_,eq⟩ := hq (H.regularR g⁻¹ a)
    have hn : p.natDegree = 0 := by
      by_cases hz : p = 0
      · rw [hz,natDegree_zero]
      have hd := poly_reciprocal_degree (m := 0) (q := q) hz (fun z => by
        rw [ep,eq,T.flow_reverse,zpow_zero,Units.val_one,one_mul,← H.regular_apply (H.regularR _ _),
          H.regular_right,map_mul,flow_of_commutes hg,mul_inv_cancel_right,H.regular_apply])
      omega
    have ha := ep 1
    rw [T.flow_one] at ha
    rw [← ha,← hp,eq_C_of_natDegree_eq_zero hn,eval_C,eval_C]
  rwa [he]

theorem centralizer_of_move [Infinite L]
    (hm : ∀ g : H.Point L, ∃ p ∈ T.half η, ∃ x ∈ T.half η, p⁻¹*g*x ∈ T.half (-η)) :
    Subgroup.centralizer (T.τ.range : Set (H.Point L)) ≤ T.τ.range := by
  intro g hg
  obtain ⟨p,hp,x,hx,he⟩ := hm g
  let y := p⁻¹*(g*x*g⁻¹)
  have hy : y ∈ T.half η := (T.half η).mul_mem ((T.half η).inv_mem hp) (half_normalized hg hx)
  have h : y*g ∈ T.half (-η) := by
    unfold y
    rw [mul_assoc,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,← mul_assoc]
    exact he
  have hh := two_limits hy h hg
  have hh' := two_limits h (g := g⁻¹) (by rw [neg_neg,mul_inv_cancel_right];exact hy)
    ((Subgroup.centralizer _).inv_mem hg)
  exact (T.τ.range.mul_mem_cancel_left hh).mp hh'

theorem maximal_of_centralizer
    (h : Subgroup.centralizer (T.τ.range : Set (H.Point L)) ≤ T.τ.range) : T.Maximal := by
  intro l R hr
  refine le_antisymm (le_trans ?_ h) hr
  rintro _ ⟨x,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  obtain ⟨u,rfl⟩ := hr hy
  rw [← map_mul,← map_mul,mul_comm]

namespace Operators
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {M : Type} [CharZero L] [IsAlgClosed L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)

theorem centralizer (hp : d.PositiveHeights) :
    Subgroup.centralizer (S.T.τ.range : Set (S.algebraic.Point L)) ≤ S.T.τ.range :=
  centralizer_of_move (S.move hp)

theorem maximal (hp : d.PositiveHeights) : S.T.Maximal :=
  maximal_of_centralizer (S.centralizer hp)

#print axioms centralizer
#print axioms maximal
end Operators
end PhaseTwo.Manuscript.Forms.Construction
