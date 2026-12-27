import RealizationHalves

/-! # The longest representative exchanges the two actual halves -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {r : ℕ} {T : H.Torus r} {η θ : Lattice r} {n : H.Point L}
  {w : Module.End ℤ (Lattice r)}

theorem switch_half (hn : T.Realizes n w) (he : ∀ a, Lattice.pair (w a) η = Lattice.pair a θ)
    {g : H.Point L} (hg : g ∈ T.half η) : n⁻¹*g*n ∈ T.half θ := by
  have hz (z : Lˣ) : n⁻¹*T.τ (cocharacter η z)*n = T.τ (cocharacter θ z) := by
    obtain ⟨s,hs,hu⟩ := hn (cocharacter η z)
    rw [hs]
    apply congrArg T.τ
    funext i
    rw [← character_unit s i,← hu,character_pair,he,← character_pair,character_unit]
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := T.half_mem.mp hg
  obtain ⟨s,hs,_⟩ := hn t
  have h : n⁻¹*u*n ∈ T.rising θ := by
    intro a
    obtain ⟨p,hp,ep⟩ := (show T.Collapses η u from hu) ((conjugate n).pull a)
    refine ⟨p,hp.trans (Hom.counit _ _),fun z => ?_⟩
    rw [ep,← Hom.point_eval,conjugate_at,T.flow_eq,T.flow_eq,← hz,mul_inv_rev,mul_inv_rev,inv_inv]
    simp only [mul_assoc,mul_inv_cancel_left]
  have hprod : n⁻¹*(T.τ t*u)*n = T.τ s*(n⁻¹*u*n) := by
    rw [← hs];simp only [mul_assoc,mul_inv_cancel_left]
  rw [hprod]
  exact (T.half θ).mul_mem (T.torus_half _ ⟨s,rfl⟩) (T.rising_half _ h)

theorem implements_inverse (hn : T.Realizes n w) (hi : ∀ a, w (w a) = a) :
    T.Realizes n⁻¹ w := by
  intro t
  obtain ⟨u,_,hu⟩ := hn t
  obtain ⟨s,hs,he⟩ := hn u
  have hst : s = t := by
    funext i
    rw [← character_unit s i,← he,← hu,hi,character_unit]
  rw [hst] at hs
  exact ⟨u,by rw [← hs,inv_inv];simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,
    mul_one],hu⟩

theorem exchanges (hn : T.Realizes n w) (hi : ∀ a, w (w a) = a)
    (he : ∀ a, Lattice.pair (w a) η = -Lattice.pair a η) (g : H.Point L) :
    g ∈ T.half η ↔ n⁻¹*g*n ∈ T.half (-η) := by
  refine ⟨switch_half hn (fun a => by rw [Torus.reverse_pair,he]),fun h => ?_⟩
  have hf (a) : Lattice.pair (w a) (-η) = Lattice.pair a η := by
    rw [Torus.reverse_pair,he,neg_neg]
  have hh := switch_half (implements_inverse hn hi) hf h
  rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hh

namespace Operators
open MatrixHull
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {M : Type} [CharZero L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)

theorem algebraic_reflection (hs : d.RootSupport) (hd : d.NoDouble) {a : F.P} (ha : a ∈ d.roots) :
    ∃ u : S.algebraic.Point L, ∀ t : TorusPoints L F.rank,
      u⁻¹ * S.T.τ t * u = S.T.τ (t * (cocharacter (d.coroot a) (character a t))⁻¹) := by
  obtain ⟨u,hu,he⟩ := S.reflection_witness hs hd ha
  refine ⟨point S.group ⟨u,hu⟩,fun t => ?_⟩
  apply faithful S.group
  rw [map_mul,map_mul,map_inv,on_point,S.on_T,S.on_T]
  exact he t

theorem exchange (hs : d.RootSupport) (hd : d.NoDouble) :
    ∃ n : S.algebraic.Point L, (∀ g, g ∈ S.T.half d.twiceRho ↔ n⁻¹*g*n ∈ S.T.half (-d.twiceRho)) ∧
      S.T.Realizes n d.cascadeAction := by
  obtain ⟨u,hu,he⟩ := S.witness (cascade_mem hs hd S.implemented S.simple_implemented)
  let n := point S.group ⟨u,hu⟩
  have hn : S.T.Realizes n d.cascadeAction := by
    intro t
    refine ⟨pullPoints L d.cascadeAction t,?_,fun a => (character_pull _ _ _).symm⟩
    apply faithful S.group
    unfold n
    rw [map_mul,map_mul,map_inv,on_point,S.on_T,S.on_T]
    exact he _ _ (fun a => (character_pull _ _ _).symm)
  exact ⟨n,exchanges hn d.cascade_involution hs.signed.height,hn⟩

theorem opposite_borel [IsAlgClosed L] (hs : d.RootSupport) (hd : d.NoDouble) :
    S.algebraic.Borel (S.T.half (-d.twiceRho)) := by
  obtain ⟨n,hn,_⟩ := S.exchange hs hd
  have he : S.T.half (-d.twiceRho) = (S.T.half d.twiceRho).comap (conjugate n⁻¹).point := by
    ext g
    rw [Subgroup.mem_comap,conjugate_at,inv_inv,hn,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
      inv_mul_cancel_right]
  rw [he]
  exact (S.borel hs hd).transport _

#print axioms algebraic_reflection
#print axioms exchange
#print axioms opposite_borel
end Operators
end PhaseTwo.Manuscript.Forms.Construction
