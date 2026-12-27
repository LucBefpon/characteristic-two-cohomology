import PhaseTwo.ManuscriptOrbitOpen
import PhaseTwo.ManuscriptOrbitInfinitesimal
import CharTwo.VertexSchemeRetraction

/-!
# Splitting the reduced Borel stabilizer over every test ring

The cocharacter obtained by adding twice rho to its Weyl transform
belongs to the fixed torus. It contracts each fixed positive root.
The regular torus projection splits the product of the two hulls.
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
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P}

omit [CharP K 2] in
theorem subgroup_product {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}
    {D U : Subgroup (G.Point K)} (ht : D ≤ T.τ.range) (hu : U ≤ T.rising η)
    (hn : Hull.Normalizes D U) {x : G.Point R} (hx : x ∈ (closed (D ⊔ U)).points R) :
    ∃ t ∈ (closed D).points R, ∃ u ∈ (closed U).points R, t*u = x := by
  let S := D ⊔ U
  let B := T.half η
  have hB : B = T.half η := rfl
  have hs : S ≤ B := sup_le (ht.trans (T.torus_half _)) (hu.trans (T.rising_half _))
  let f := (Torus.schemeProjection hB).comp (Hull.along hs)
  let g := (Hull.incl T.τ.range).comp f
  have hpair (z : S) :
      g.point (Hull.member S z.property) ∈ D ∧
      (g.point (Hull.member S z.property))⁻¹ * z.val ∈ U := by
    obtain ⟨t,ht',u,hu',he⟩ := hn.product.le z.property
    obtain ⟨a,rfl⟩ := ht ht'
    have hg : g.point (Hull.member S z.property) = T.τ a := by
      change (Hull.incl T.τ.range).point ((Torus.schemeProjection hB).point
        ((Hull.along hs).point (Hull.member S z.property))) = _
      rw [Hull.along_member hs z,Torus.schemeProjection_ground hB (⟨z.val,hs z.property⟩ : B),
        Torus.projection_apply hB _ a (hu hu') he]
    rw [hg,← he,inv_mul_cancel_left]
    exact ⟨ht',hu'⟩
  obtain ⟨p,rfl⟩ := hx
  refine ⟨g.point p,?_,_,(Hull.points _ _).mpr
    (Hull.factor_in (H := U) f (fun z => (hpair z).2) p),mul_inv_cancel_left _ _⟩
  apply (Hull.points D _).mpr
  intro a ha
  have hf : g.pull a = 0 := by
    apply Hull.equality_of_members
    intro z
    rw [map_zero]
    exact ha _ (hpair z).1
  rw [Hom.point_eval,hf,map_zero]

def fixedFlow (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : F.Y :=
  d.twiceRho + dualEnd w.toLinearMap d.twiceRho

omit [Algebra.FiniteType K A] in
theorem flow_mem (d : F.Data) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (z : Kˣ) : F.T.τ (cocharacter (fixedFlow d w) z) ∈ fixed_torus F n := by
  rw [← SetLike.mem_coe,← norm_points hn hi]
  let t := cocharacter d.twiceRho z
  obtain ⟨u,hu,hc⟩ := hn t
  refine ⟨t,?_⟩
  dsimp only
  rw [hu,← map_mul]
  apply congrArg F.T.τ
  apply character_separates_points
  intro a
  rw [character_mul,← hc,show t = _ from rfl,character_pair,character_pair,character_pair,
    fixedFlow,pair_add,pair_dualEnd,zpow_add]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem flow_positive (h : d.RootSupport) {a : F.P} (ha : a ∈ d.roots)
    (hw : w a = a) : 0 < Lattice.pair a (fixedFlow d w) := by
  rw [fixedFlow,pair_add,pair_dualEnd,LinearEquiv.coe_coe,hw]
  exact add_pos (h.positive _ ha) (h.positive _ ha)

theorem upper_rising (red : G.Reductive)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    upperOn d J ≤ F.T.rising (fixedFlow d w) := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,ha,q,z,rfl⟩
  have hr := subsystem_subset d J ha
  exact (q.contracted _ (flow_positive rank.support hr ((hj a hr).mpr ha)) z).rising

theorem upper_disjoint (red : G.Reductive)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    {u : G.Point K} (hu : u ∈ upperOn d J) (hm : u ∈ moving_group F n) : u = 1 := by
  have hc := Subgroup.mem_centralizer_iff.mp (neutral_le _ hm)
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p,hp,he⟩ := upper_rising red hj hu a
  have h : p = Polynomial.C (u.eval a) := by
    apply poly_units_ext
    intro z
    rw [he,F.T.flow_eq,hc _ (flow_mem d hn hi z),mul_inv_cancel_right,Polynomial.eval_C]
  rw [h,Polynomial.eval_C] at hp
  rw [Point.one_eval,Algebra.algebraMap_self_apply,hp]

end PhaseTwo.ManuscriptOrbit
