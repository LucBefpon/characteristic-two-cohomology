import TargetBridgeNeighborhood
import TargetBridgeSubspace

/-!
Principal neighborhoods for the released locally ringed space of an open.
No domain or finite type assumption on the affine ring is needed.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- The chart condition without any finite generation requirement. -/
def HasCharts {K Z : Type} [Field K] [TopologicalSpace Z] (L : LRS K Z) : Prop :=
  ∀ x : Z, ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (U : Opens Z),
    x ∈ U ∧ Nonempty (Chart L B U)

theorem AffineOpens.hasCharts {K Z : Type} [Field K] [TopologicalSpace Z] {L : LRS K Z}
    (h : AffineOpens L) : HasCharts L := by
  intro x
  obtain ⟨B,_,_,_,u,hu,hx⟩ := h x
  exact ⟨B,_,_,hu.image,hx,⟨hu.asChart⟩⟩

variable {K R T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing T]
    [Algebra K T] [Algebra R T] [IsScalarTower K R T]

/-- The *actual* map on stalks of a localization is bijective. Lift first
from T to the original stalk, then invert the complement of q. -/
theorem Spec.map_stalk_localization (K : Type) [Field K] [Algebra K R] [Algebra K T]
    [IsScalarTower K R T] (D : Submonoid R) [IsLocalization D T] (q : PrimeSpectrum T) :
    Function.Bijective ((Spec.map (IsScalarTower.toAlgHom K R T)).map q) := by
  let u := IsScalarTower.toAlgHom K R T
  let p := comap (algebraMap R T) q
  let A := Localization.AtPrime p.asIdeal
  let C := Localization.AtPrime q.asIdeal
  let i : A →+* C := ((Spec.map u).map q).toRingHom
  have hi (r : R) : i (algebraMap R A r) = algebraMap T C (algebraMap R T r) :=
    Spec.map_coord u q r
  have invert (d : D) : IsUnit (algebraMap R A d.val) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal d.val).mpr
    exact Ideal.notMem_of_isUnit q.asIdeal (IsLocalization.map_units T d)
  let j : T →+* A := IsLocalization.lift invert
  have hj (r : R) : j (algebraMap R T r) = algebraMap R A r := IsLocalization.lift_eq _ _
  have ij : i.comp j = algebraMap T C := by
    apply IsLocalization.ringHom_ext D
    exact RingHom.ext fun r => (congrArg i (hj r)).trans (hi r)
  have invert' (t : q.asIdeal.primeCompl) : IsUnit (j t.val) := by
    apply ((Spec.map u).unit q _).mp
    change IsUnit ((i.comp j) t.val)
    rw [ij]
    exact IsLocalization.map_units C t
  let k : C →+* A := IsLocalization.lift invert'
  have hk (t : T) : k (algebraMap T C t) = j t := IsLocalization.lift_eq _ _
  have ki : k.comp i = RingHom.id A := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    exact RingHom.ext fun r => (congrArg k (hi r)).trans ((hk _).trans (hj r))
  have ik : i.comp k = RingHom.id C := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    exact RingHom.ext fun t => (congrArg i (hk t)).trans (DFunLike.congr_fun ij t)
  have left : Function.LeftInverse k i := fun t => DFunLike.congr_fun ki t
  have right : Function.RightInverse k i := fun t => DFunLike.congr_fun ik t
  exact ⟨left.injective,right.surjective⟩

namespace openSpec
variable (K) {W : Opens (PrimeSpectrum R)} {r : R}

/-- The map from Spec R[1/r] into an open containing D(r). -/
def principal (h : basicOpen r ≤ W) : Hom (Spec K (Localization.Away r)) (openSpec K W) :=
  factor (Spec.map (IsScalarTower.toAlgHom K R (Localization.Away r))) fun q =>
    h ((localization_away_comap_range (Localization.Away r) r).subset ⟨q,rfl⟩)

theorem principal_open (h : basicOpen r ≤ W) : (principal K h).IsOpenImmersion := by
  refine ⟨Topology.IsOpenEmbedding.of_comp _ W.isOpenEmbedding'
    (localization_away_isOpenEmbedding (Localization.Away r) r),fun q => ?_⟩
  exact Spec.map_stalk_localization K (Submonoid.powers r) q

theorem principal_image (h : basicOpen r ≤ W) (x : W) :
    x ∈ (principal_open K h).image ↔ x.val ∈ basicOpen r := by
  constructor
  · rintro ⟨q,rfl⟩
    exact (localization_away_comap_range (Localization.Away r) r).subset ⟨q,rfl⟩
  intro m
  obtain ⟨q,hq⟩ := (localization_away_comap_range (Localization.Away r) r).symm.subset m
  exact ⟨q,Subtype.ext hq⟩

theorem hasCharts (W : Opens (PrimeSpectrum R)) : HasCharts (openSpec K W) := by
  intro x
  obtain ⟨_,⟨r,rfl⟩,m,h⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open x.property W.isOpen
  have i : basicOpen r ≤ W := h
  exact ⟨Localization.Away r,_,_,(principal_open K i).image,
    (principal_image K i x).mpr m,⟨(principal_open K i).asChart⟩⟩

#print axioms Spec.map_stalk_localization
#print axioms principal_open
#print axioms principal_image
#print axioms hasCharts

end openSpec
end
end TargetBridge
