import PhaseTwo.ManuscriptOrbitOverlap

/-!
# Tangent lower bounds in the moving Levi

Inject the kernel of the restricted orbit differential in L into the
scheme stabilizer B ∩ L ∩ C_y in G. On the group side we conjugate by
a torus point to realize the chosen lift of the involution.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A M : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {L : AffineGroup K M} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

theorem moving_lower (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    {Z : Type} [AddCommGroup Z] [Module K Z] {E : L.lie →ₗ[K] Z}
    (hE : OrbitRank.Full E (subgroupLie FL.plus) (dL.D - dL.f))
    {D : G.SubgroupEquations} {t : G.Point K} (ht : t ∈ F.T.τ.range)
    (hk : ∀ v ∈ E.ker, localAd t (ι.tangent v) ∈ tangent D) :
    F.rank ≤ finrank K (tangent (movingStab F n D)) + a_w w := by
  let := L.finite_lie
  let := G.finite_lie
  let W := (E.domRestrict (subgroupLie FL.plus)).ker
  let p := (localAd t).comp (ι.tangent.comp ((subgroupLie FL.plus).subtype.comp W.subtype))
  have hi' : Function.Injective p := fun _ _ he =>
    Subtype.ext (Subtype.ext (ι.inj_tangent hι.1 ((localAdEquiv t).injective he)))
  have hr {H : Subgroup (G.Point K)} (hm : t ∈ H) {v : G.lie} (hv : v ∈ subgroupLie H) :
      localAd t v ∈ subgroupLie H :=
    subgroupLie_localAd_mem (fun b hb => H.mul_mem (H.mul_mem hm hb) (H.inv_mem hm)) hv
  have hp (v : W) : p v ∈ tangent (movingStab F n D) := by
    rw [movingStab,tangent_inter,tangent_inter,tangent_closed,tangent_closed]
    refine ⟨⟨hk _ v.property,hr (F.torus_plus ht) ?_⟩,
      hr ((moving_data red d hn ((invol_iff _).mp hi)).2.2.1 ht) (hl _)⟩
    intro a ha
    change v.val.val.val.lin (ι.pull a) = 0
    exact v.val.property _ fun g hg => ha _ (positive_map red redL h hg)
  have hb := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (p.codRestrict _ hp) from
      fun _ _ he => hi' (congrArg Subtype.val he))
  have h₁ := (E.domRestrict (subgroupLie FL.plus)).finrank_range_add_finrank_ker
  rw [hE.borel,← (dL.orbit_defect redL).dimension] at h₁
  have h₂ := borel_lower FL dL
  have h₃ := moving_rank h
  have h₄ : FL.rank = F.rank := by
    have hf := e.finrank_eq
    change finrank ℤ (Fin FL.rank → ℤ) = finrank ℤ (Fin F.rank → ℤ) at hf
    rwa [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at hf
  dsimp only [W] at hb
  omega

theorem lie_lower (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    (r : dL.CascadeParameters) :
    let y := lieImage ι ⟨r.X,(r.manuscript redL).2.1⟩
    F.rank ≤ finrank K (tangent (movingStab F n
      ((G.coneAction red.smooth).schemeStabilizer (coneEval y.val y.property)))) + a_w w := by
  intro y
  obtain ⟨_,_,_,_,hr⟩ := r.manuscript_with_ranks redL
  apply moving_lower red redL hι h hn hi hl hr.lie F.T.τ.range.one_mem
  intro v hv
  rw [coneDifferential_ker,LinearMap.mem_ker] at hv
  rw [localAd_one,tangent_stabilizer,coneDifferential_ker,LinearMap.mem_ker]
  change G.model.ad (ι.tangent r.X) (ι.tangent v) = 0
  rw [← tangent_bracket,hv,map_zero]

theorem group_lower (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    (r : dL.CascadeParameters) :
    F.rank ≤ finrank K (tangent (movingStab F n
      ((G.involutionAction red.smooth).schemeStabilizer (involutionEval n hi)))) + a_w w := by
  obtain ⟨hr,_,_,_,hE⟩ := r.manuscript_with_ranks redL
  have hm : (ι.point r.n : G.Point K)^2 = 1 := by rw [← map_pow,hr,map_one]
  obtain ⟨t,ht,he⟩ := conjugate_lifts_by_torus red d hn (h.implements redL r)
    ((invol_iff _).mp hi) ((invol_iff _).mp hm)
  apply moving_lower red redL hι h hn hi hl hE.group ht
  intro v hv
  rw [involutionDifferential_ker,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply] at hv
  rw [tangent_stabilizer,involutionDifferential_ker,LinearMap.mem_ker,LinearMap.add_apply,
    LinearMap.id_apply,← localAd_mul,← he,inv_mul_cancel_right,localAd_mul,
    ← Hom.adjoint_map,← map_add,← map_add,hv,map_zero,map_zero]

end PhaseTwo.ManuscriptOrbit
