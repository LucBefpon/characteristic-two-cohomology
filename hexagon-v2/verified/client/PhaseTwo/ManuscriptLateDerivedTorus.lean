import PhaseTwo.ManuscriptLateClassicalCover
import PhaseTwo.ResidualRootChamber
import PhaseTwo.ResidualRootReflection

/-! # Corollary 12.5, torus of the commutator subgroup

Use the image of the integral restriction to simple coroots as the
character lattice of the derived torus. Its intersection description
also supplies the factorization by the center on ground-field points.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Residual PhaseTwo.Rep
open CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {ι : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {r : ℕ} {T : L.Torus r} {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

structure Placement (d : F.Data) (ι : L.Hom G) (T : L.Torus r)
    (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r) : Prop where
  closed : ι.ClosedImmersion
  image : (ι.point (R := K)).range = _root_.commutator (G.Point K)
  onto : Function.Surjective ρ
  kernel : ∀ a, ρ a = 0 ↔ restriction d a = 0
  placed : Placed F ρ ι T
  exact : ∀ t, F.T.τ t ∈ (ι.point (R := K)).range → ∃ u, pullPoints K ρ u = t

theorem placement (red : G.Reductive) (d : F.Data) (h : ι.ClosedImmersion)
    (hi : (ι.point (R := K)).range = _root_.commutator (G.Point K)) :
    ∃ (r : ℕ) (T : L.Torus r) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r), Placement d ι T ρ := by
  obtain ⟨r,ρ,hρ,hk⟩ : ∃ (r : ℕ) (ρ : F.P →ₗ[ℤ] CharTwo.Lattice r),
      Function.Surjective ρ ∧ ∀ a, ρ a = 0 ↔ restriction d a = 0 := by
    let b := Module.finBasis ℤ (restriction d).range
    refine ⟨_,b.equivFun.toLinearMap.comp (restriction d).rangeRestrict,
      b.equivFun.surjective.comp (restriction d).surjective_rangeRestrict,fun a => ?_⟩
    change b.equivFun ((restriction d).rangeRestrict a) = 0 ↔ _
    rw [map_eq_zero_iff _ b.equivFun.injective]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hr : (subtorus F.T hρ).τ.range ≤ ι.point.range := by
    rintro _ ⟨t,rfl⟩
    rw [subtorus_at,hi]
    obtain ⟨z,hz⟩ := solve_torus (root_structure K G red F d).1.support
      (pullPoints K ρ t) (fun a ha => by rw [character_pull,(hk _).mpr ha,character_zero])
    rw [← hz]
    have he := sc_mem red d z
    rwa [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground] at he
  obtain ⟨T,ht⟩ := lift_torus h hr
  refine ⟨r,T,ρ,h,hi,hρ,hk,fun t => (ht t).trans (subtorus_at F.T hρ t),fun t he => ?_⟩
  rw [hi,← derived_range red] at he
  obtain ⟨s,hs⟩ := ρ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hρ)
  refine ⟨pullPoints K s t,?_⟩
  funext i
  rw [← character_unit (pullPoints K ρ (pullPoints K s t)) i,character_pull,character_pull]
  have hk' : restriction d (s (ρ (unitVector i)) - unitVector i) = 0 :=
    (hk _).mp (by rw [map_sub,show ρ (s (ρ (unitVector i))) = ρ (unitVector i) from
      LinearMap.congr_fun hs _,sub_self])
  have he' := torus_kernel red d he _ hk'
  rw [sub_eq_add_neg,character_add,character_neg,mul_inv_eq_one] at he'
  rw [he',character_unit]

namespace Placement
variable (p : Placement d ι T ρ)
include p

theorem product (red : G.Reductive) (t : TorusPoints K F.rank) :
    ∃ u z, t = pullPoints K ρ u * z ∧ F.T.τ z ∈ Subgroup.center (G.Point K) := by
  obtain ⟨x,hx,c,hc,he⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show F.T.τ t ∈ _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) by
      rw [center_generate red]; exact Subgroup.mem_top _)
  obtain ⟨z,rfl⟩ := fixed_maximal red F.maximal
    (fun _ => (Subgroup.mem_center_iff.mp hc _).symm)
  have hr : F.T.τ (t*z⁻¹) ∈ ι.point.range := by
    rw [map_mul,map_inv,← he,mul_inv_cancel_right,p.image]
    exact hx
  obtain ⟨u,hu⟩ := p.exact _ hr
  exact ⟨u,z,by rw [hu,inv_mul_cancel_right],hc⟩

theorem maximal (red : G.Reductive) : T.Maximal := by
  intro k W hw
  apply le_antisymm _ hw
  rintro _ ⟨s,rfl⟩
  have hi : ι.point (W.τ s) ∈ F.T.τ.range := by
    apply fixed_maximal red F.maximal
    intro t
    obtain ⟨u,z,rfl,hz⟩ := p.product red t
    obtain ⟨v,hv⟩ := hw (show T.τ u ∈ T.τ.range from ⟨u,rfl⟩)
    have he : ι.point (W.τ s) * ι.point (T.τ u) = ι.point (T.τ u) * ι.point (W.τ s) := by
      rw [← hv,← map_mul,← map_mul,← map_mul,← map_mul,mul_comm s v]
    rw [map_mul,← p.placed u,← mul_assoc,he,mul_assoc,mul_assoc,
      Subgroup.mem_center_iff.mp hz (ι.point (W.τ s))]
  obtain ⟨t,ht⟩ := hi
  obtain ⟨u,hu⟩ := p.exact t ⟨W.τ s,ht.symm⟩
  exact ⟨u,p.closed.injective (by rw [p.placed u,hu,ht])⟩

end Placement
end
end PhaseTwo.ManuscriptLate.Classical
