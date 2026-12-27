import PhaseTwo.UpperFieldFlag

/-! # Transporting contracting orbits across semilinear group isomorphisms -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}
open Polynomial
variable (p : Transport σ G H)

theorem Transport.collapses {T : G.Torus r} {U : H.Torus r}
    (hτ : ∀ t, U.τ (tuple σ t) = p.points (T.τ t))
    {η : Lattice r} {x : G.Point K} (hx : T.Collapses η x) :
    U.Collapses η (p.points x) := by
  intro b
  obtain ⟨a,ha⟩ := p.fromTarget b
  obtain ⟨q,h0,hq⟩ := hx a
  refine ⟨q.map σ.toRingHom,?_,fun t => ?_⟩
  · have h := ha 1
    rw [map_one,Point.one_eval,Point.one_eval,Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply] at h
    rw [eval_map,← map_zero σ.toRingHom,eval₂_at_apply,h0]
    exact h.symm
  obtain ⟨z,rfl⟩ := (units σ).surjective t
  change (q.map σ.toRingHom).eval (σ.toRingHom (z:K)) = _
  rw [eval_map,eval₂_at_apply,hq,U.flow_eq,T.flow_eq,← tuple_cocharacter,hτ]
  change σ _ = _
  rw [← ha,map_mul,map_mul,map_inv]

theorem Transport.rising (T : G.Torus r) (η : Lattice r) (x : G.Point K) :
    p.points x ∈ (p.torus T).rising η ↔ x ∈ T.rising η := by
  refine ⟨fun h => ?_, p.collapses (p.chart_map T)⟩
  have hc : ∀ t, T.τ (tuple σ.symm t) = p.symm.points ((p.torus T).τ t) := by
    intro t
    change _ = p.points.symm (p.chart T t)
    rw [MulEquiv.eq_symm_apply]
    change p.points (T.τ ((tuple σ).symm t)) = _
    rfl
  have hx := p.symm.collapses hc (η := η) (x := p.points x) h
  change T.Collapses η (p.points.symm (p.points x)) at hx
  rwa [MulEquiv.symm_apply_apply] at hx

end PhaseTwo.UpperField
