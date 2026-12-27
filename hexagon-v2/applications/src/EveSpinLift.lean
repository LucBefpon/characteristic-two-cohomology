import EveSpinRank
import SpinDirectTarget
import PhaseTwo.ManuscriptLateConeSquares
import PhaseTwo.RepLie

/-! The matrix on the released cone and its unique restricted-null lift on
field points. No injectivity on the entire tangent space is required. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open CharTwo.AffineGroup.Representation

def project (π : G.Hom (special K n alt)) : G.lie →ₗ[K] End n alt K :=
  ((SpinComparison.natural K n alt).lieMatrix (basis K n alt)).comp π.tangent

theorem project_lie (π : G.Hom (special K n alt)) (x : G.lie) :
    SO.Lie (project π x) := by
  rw [project,LinearMap.comp_apply,natural_lie]
  exact lieMatrix_lie _

theorem matrix_act (y : (special K n alt).Point K) (v : (special K n alt).lie) :
    (SpinComparison.natural K n alt).lieMatrix (basis K n alt) (localAd y v) =
      toMatrix y * (SpinComparison.natural K n alt).lieMatrix (basis K n alt) v *
        toMatrix y⁻¹ := by
  have h : (localAd y v).val.lin = (special K n alt).adj y⁻¹ v.val.lin :=
    ((special K n alt).adj_base y⁻¹ v.val.lin).symm
  rw [lieMatrix_apply,h,matrixOf_adj,inv_inv,← natural_point,← natural_point]
  rfl

variable [Algebra.FiniteType K A]

theorem project_cone (π : G.Hom (special K n alt)) (x : Null G) :
    (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
      ((coneEval x.val x.property).comp π.pullN) = project π x.val := by
  ext i j
  rw [coneMatrix_apply,AlgHom.comp_apply,ConeDescent.point_eval,coneEval_poly,
    linearJet_apply,Restricted.atVector_linear]
  rfl

variable [IsAlgClosed K]

theorem project_ad (red : G.Reductive) (π : G.Hom (special K n alt)) (g : G.Point K) (v : G.lie) :
    project π (localAd g v) = toMatrix (π.point g) * project π v * toMatrix (π.point g⁻¹) := by
  rw [project,LinearMap.comp_apply,LinearMap.comp_apply,
    ← Hom.tangent_localAd red.smooth,matrix_act,map_inv π.point]

theorem project_mul (red : G.Reductive) (π : G.Hom (special K n alt)) (g : G.Point K) (v : G.lie) :
    project π (localAd g v) * toMatrix (π.point g) = toMatrix (π.point g) * project π v := by
  rw [project_ad red,mul_assoc (_ * _),← map_mul,← map_mul,inv_mul_cancel,
    map_one,map_one,mul_one]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem project_injective {x y : G.lie} (he : project π x = project π y) :
    π.tangent x = π.tangent y :=
  (natural_faithful K n alt).lie_injective (basis K n alt) he

theorem null_ext (red : G.Reductive) (hp : CentralIsogeny π) {x y : G.lie}
    (hx : G.rsq x = 0) (hy : G.rsq y = 0) (he : project π x = project π y) : x = y := by
  have h : π.tangent (x-y) = 0 := by rw [map_sub,project_injective he,sub_self]
  apply sub_eq_zero.mp
  apply hp.tangent_ker_rsq_zero red h
  have h' := hp.tangent_ker_rsq_add h y
  rw [add_sub_cancel,hy,hx,zero_add] at h'
  exact h'.symm

theorem lift_null (red : G.Reductive) (hp : CentralIsogeny π) (hn : 0 < n)
    (h₂ : alt = true → 2 ≤ n) {X : End n alt K} (h : SO.Lie X) (hs : X ^ 2 = 0) :
    ∃! x : Null G, project π x.val = X := by
  obtain ⟨y,rfl⟩ := ((Direct.full K n alt).lie X).mpr h
  have hy := ((natural_faithful K n alt).rsq_zero_iff (basis K n alt) y).mpr hs
  obtain ⟨x,hx,h'⟩ := ConeDescent.lift red (Direct.reductive K hn h₂) hp y hy
  have he : project π x = _ := congrArg ((SpinComparison.natural K n alt).lieMatrix
    (basis K n alt)) h'
  exact ⟨⟨x,hx⟩,he,fun z hz => Subtype.ext (null_ext red hp z.property hx (hz.trans he.symm))⟩

theorem ambient_bounds (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    0 < n ∧ (alt = true → 2 ≤ n) := by
  refine ⟨by omega,fun ha => ?_⟩
  obtain ⟨s,hs⟩ := he ha
  omega

theorem lift_printed (red : G.Reductive) (hp : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃! x : Null G, (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
      ((coneEval x.val x.property).comp π.pullN) = printed K n r alt := by
  have b := ambient_bounds hl hr he
  have h := printed_rank K hl hr he
  simp only [project_cone]
  exact lift_null red hp b.1 b.2 h.1 h.2.1

theorem lift_conjugate (red : G.Reductive) (hp : CentralIsogeny π) {x y : Null G}
    (hc : SO.Conjugate (project π x.val) (project π y.val)) :
    ∃ g : G.Point K, tr x g = y ∧
      g * (expPoint red x).val * g⁻¹ = (expPoint red y).val := by
  obtain ⟨P,hP,h⟩ := hc
  obtain ⟨z,rfl⟩ := (field_range P).mpr hP
  obtain ⟨g,rfl⟩ := hp.point_surjective z
  have he : tr x g = y := by
    apply Subtype.ext
    apply null_ext red hp (tr x g).property y.property
    change project π (localAd g x.val) = _
    rw [project_ad red,h,mul_assoc,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,mul_one]
  refine ⟨g,he,?_⟩
  rw [← he]
  exact (expPoint_equivariant red g x).symm

theorem lift_reference_blocks (red : G.Reductive) (hp : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (o : Bool) {x y : Null G}
    (hx : project π x.val = SO.reference alt n r K)
    (hy : project π y.val = blocks K alt o (indices n r)) :
    ∃ g : G.Point K, tr x g = y ∧ g * (expPoint red x).val * g⁻¹ = (expPoint red y).val :=
  lift_conjugate red hp (by rw [hx,hy]; exact reference_blocks K hl hr he o)

#print axioms project_cone
#print axioms project_ad
#print axioms null_ext
#print axioms lift_printed
#print axioms lift_reference_blocks
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
