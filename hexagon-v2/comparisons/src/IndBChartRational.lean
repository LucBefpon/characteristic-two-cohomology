import IndBChartComparison

/-!
The finite chart equalizer is small enough to carry the actual rational
representation type of the release. Its unique coaction is characterized
by the scalar rule in translated charts on every base change.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell.Atlas
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive) (a : F.P)
  (R : Type) [CommRing R] [Algebra K R]
local notation "sep" => G.separating_of_smooth red.smooth

def chartExtension : (R ⊗[K] ChartSpace d red a K) ≃ₗ[R] ChartSpace d red a R :=
  (LinearEquiv.baseChange K R _ _ (chartGround d red a).symm).trans (chartOver d red a R)

theorem chartExtension_tmul (r : R) (x : ChartSpace d red a K) (t : (charts d red).tags) :
    (chartExtension d red a R (r ⊗ₜ[K] x)).val t =
      r • TensorProduct.map (Algebra.ofId K R).toLinearMap LinearMap.id (x.val t) := by
  obtain ⟨y,rfl⟩ := (chartGround d red a).surjective x
  rw [chartExtension,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply]
  have h := chart_natural d red a (Algebra.ofId K R) ((1:K) ⊗ₜ[K] y) t
  rw [TensorProduct.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply,map_one] at h
  have e : r ⊗ₜ[K] y = r • ((1:R) ⊗ₜ[K] y) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [e,map_smul]
  exact congrArg (r • ·) h

/-- This condition can be read entirely on individual chart functions
using chartExtension_tmul, without knowing a coaction on any other space. -/
def ActsOnCharts (Y : G.Representation (ChartSpace d red a K)) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (g : G.Point R) (x : R ⊗[K] ChartSpace d red a K),
    Transports g (chartExtension d red a R x)
      (chartExtension d red a R (Y.onTest R g x))

theorem charts_iff_intertwines (Y : G.Representation (ChartSpace d red a K)) :
    ActsOnCharts d red a Y ↔
      Y.Intertwines (d.costandard red a) (chartGround d red a).symm.toLinearMap := by
  rw [Representation.intertwines_test]
  constructor
  · intro h R _ _ g x
    exact ((chart_action d red a g _ _).mp (h R g x)).symm
  intro h R _ _ g x
  exact (chart_action d red a g _ _).mpr (h R g x).symm

theorem chart_rational : ∃! Y, ActsOnCharts d red a Y := by
  let e := (chartGround d red a).symm
  obtain ⟨Y,hY⟩ := Representation.induce (d.costandard red a) e.toLinearMap
    e.injective (fun _ _ => e.surjective _)
  refine ⟨Y,(charts_iff_intertwines d red a Y).mpr hY,?_⟩
  intro Z hZ
  have y := (Representation.intertwines_points sep _ _ _).mp hY
  have z := (Representation.intertwines_points sep _ _ _).mp
    ((charts_iff_intertwines d red a Z).mp hZ)
  apply Representation.equals_on_points sep
  intro g x
  exact e.injective ((z g x).symm.trans (y g x))

def chartRep : G.Representation (ChartSpace d red a K) :=
  (chart_rational d red a).choose

theorem chartRep_action : ActsOnCharts d red a (chartRep d red a) :=
  (chart_rational d red a).choose_spec.1

theorem chartRep_from :
    (chartRep d red a).Intertwines (d.costandard red a) (chartGround d red a).symm.toLinearMap :=
  (charts_iff_intertwines d red a _).mp (chartRep_action d red a)

theorem chartRep_to :
    (d.costandard red a).Intertwines (chartRep d red a) (chartGround d red a).toLinearMap := by
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  let e := chartGround d red a
  have h := (Representation.intertwines_points sep _ _ _).mp (chartRep_from d red a) g (e x)
  change (d.costandard red a).onPoints g (e.symm (e x)) =
    e.symm ((chartRep d red a).onPoints g (e x)) at h
  apply e.symm.injective
  change e.symm ((chartRep d red a).onPoints g (e x)) =
    e.symm (e ((d.costandard red a).onPoints g x))
  rw [←h,e.symm_apply_apply,e.symm_apply_apply]

theorem chartRep_points (g : G.Point K) (x y : ChartSpace d red a K) :
    Transports g x y ↔ y = (chartRep d red a).onPoints g x := by
  obtain ⟨u,rfl⟩ := (chartGround d red a).surjective x
  obtain ⟨v,rfl⟩ := (chartGround d red a).surjective y
  have h := (Representation.intertwines_points sep _ _ _).mp (chartRep_to d red a) g u
  rw [LinearEquiv.coe_coe] at h
  rw [h]
  change Transports g ((charts d red).readCharts (ground d red a u))
      ((charts d red).readCharts (ground d red a v)) ↔ _
  rw [transport_read,(chartGround d red a).injective.eq_iff,←(ground d red a).injective.eq_iff,
    ground_action]
  rfl

#print axioms chartExtension_tmul
#print axioms chart_rational
#print axioms chartRep_action
#print axioms chartRep_from
#print axioms chartRep_to
#print axioms chartRep_points
end IndB.Borel
