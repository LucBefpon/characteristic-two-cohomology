import PhaseTwo.ManuscriptPicardLabelAction
import PhaseTwo.ResidualCocharPosition

/-!
# Corollary 10.3, the torus above the given torus on all test algebras

A point over the ambient torus commutes with every torus point over the
ground field. Indeed its commutators with those points lie in the central
kernel, of bounded exponent, and the ground-field torus is divisible.
This works even when the kernel is nonreduced.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Labels

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open _root_.PhaseTwo.Residual
variable {j : H.P →ₗ[ℤ] F.P}
    {R : Type} [CommRing R] [Algebra K R]

private def chart (ρ : Y.Hom (Der G)) (F : Y.Flag) : G.SplitMap F.rank where
  hom R _ _ := (project ρ).point.comp (F.T.splitMap.hom R)
  natural := by
    intro R S _ _ _ _ p x
    change (project ρ).point (Point.extend p (F.T.splitMap.hom R x)) = (project ρ).point _
    rw [F.T.splitMap.natural]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [CharP K 2] in
theorem pull_test (hp : Placed H j (project ρ) F.T) (t : Fin F.rank → Rˣ) :
    (project ρ).point (F.T.splitMap.hom R t) =
      H.T.splitMap.hom R (pushUnits R (torusDual j) t) := by
  refine SplitMap.hom_ext (f := chart ρ F) (g := cochart H.T (torusDual j)) ?_ R t
  intro u
  change (project ρ).point (F.T.splitMap.hom K u) =
    H.T.splitMap.hom K (pushUnits K (torusDual j) u)
  rw [F.T.splitMap_ground,H.T.splitMap_ground,pushUnits_dual,hp]

omit [Algebra.FiniteType K C] in
theorem Aligned.preimage_test (h : Aligned ρ F H) (hρ : SchemeCover ρ) (x : Y.Point R) :
    x ∈ (F.T.splitMap.hom R).range ↔ (project ρ).point x ∈ (H.T.splitMap.hom R).range := by
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨j,hj,_⟩ := h.pull
    exact ⟨_,(pull_test hj t).symm⟩
  intro hx
  apply centralizer_torus hρ.reductive F.maximal
  intro t
  obtain ⟨n,hn,hexp⟩ := kernel_exponent hρ.reductive hρ.isogeny
  obtain ⟨a,ha,he⟩ := F.T.pow_surjective hn (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
  obtain ⟨u,hu⟩ := (h.torus a).mp ha
  let b := base R a
  have hp : (project ρ).point b = base R (H.T.τ u) := by
    rw [hu]
    rfl
  let z := x * b * x⁻¹ * b⁻¹
  have hk : ρ.point z = 1 := by
    apply Hull.point_inj (_root_.commutator (G.Point K))
    change (project ρ).point z = (derIncl G).point 1
    rw [show z = x * b * x⁻¹ * b⁻¹ from rfl,map_mul,map_mul,map_mul,map_inv,map_inv,hp,
      commutes_of_torus hx u,mul_inv_cancel_right,mul_inv_cancel,map_one]
  have hc : Commute z b := (Subgroup.mem_center_iff.mp (hρ.isogeny.central R z hk) b).symm
  have hz : z*b = x*b*x⁻¹ := inv_mul_cancel_right _ _
  have hh := congrArg (· ^ n) hz
  rw [hc.mul_pow,hexp R z hk,one_mul,conj_pow] at hh
  rw [← he,show base R (a^n) = b^n from map_pow (Point.extend (Algebra.ofId K R)) a n]
  exact mul_inv_eq_iff_eq_mul.mp hh.symm


end PhaseTwo.ManuscriptPicard.Labels
