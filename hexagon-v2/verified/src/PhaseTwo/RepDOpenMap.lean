import PhaseTwo.RepDLocalRange
import PhaseTwo.ChartAway
import CharTwo.VertexOrbitOpenCompatible

/-!
# Dominant equivariant rational maps between the actual open orbits

Represent a rational map on a principal open of the source orbit.
The image on every test ring factors through the orbit open of the
target. Equivariance is tested wherever both arguments are defined.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
open _root_.PhaseTwo.Chart CharTwo.OrbitOpen
open CharTwo.AffineGroup.AlgebraAction

variable {G : AffineGroup K A} {X : G.AlgebraAction B} {x : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

def OpenRationalMap (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) : Prop :=
  ∃ s ∈ charts (Y.orbitAt y), ∃ f : B →ₐ[K] Localization.Away s,
    Function.Injective f ∧ Covers f (charts (X.orbitAt x)) ∧
    ∀ (D : Type) [CommRing D] [Algebra K D] (p : C →ₐ[K] D) (hp : IsUnit (p s))
      (g : G.Point D) (hg : IsUnit (Y.point p g s)),
      (awayLiftAlgHom (Y.point p g) hg).comp f = X.point ((awayLiftAlgHom p hp).comp f) g

theorem shrink_map {s t : C} (ht : IsUnit (loc K t s)) {p : C →ₐ[K] R}
    (hp : IsUnit (p t)) (hs : IsUnit (p s)) :
    (awayLiftAlgHom p hp).comp (awayLiftAlgHom (loc K t) ht) = awayLiftAlgHom p hs := by
  apply loc_ext
  rw [AlgHom.comp_assoc,loc_eval,loc_eval,loc_eval]

variable [IsDomain A] [Algebra.FiniteType K A]

theorem orbit_shrink_map (hi : Function.Injective (X.orbitAt x))
    (hj : Function.Injective (Y.orbitAt y)) {s : C} (hs : s ≠ 0)
    {f : B →ₐ[K] Localization.Away s} (hf : Function.Injective f) :
    ∃ t ∈ charts (Y.orbitAt y), s ∣ t ∧ ∃ h : IsUnit (loc K t s),
      Function.Injective ((awayLiftAlgHom (loc K t) h).comp f) ∧
      Covers ((awayLiftAlgHom (loc K t) h).comp f) (charts (X.orbitAt x)) := by
  let := Function.Injective.isDomain _ hj
  obtain ⟨b,hb,hb'⟩ := generic_free _ hi
  obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj s (f b)
  have hc' : c ≠ 0 := by
    intro h
    rw [h,map_zero] at hc
    exact hb (hf (((loc_unit K s).pow n).mul_left_inj.mp
      (hc.trans (by rw [map_zero,zero_mul]))))
  obtain ⟨a,ha,ha'⟩ := generic_basis (Y.orbitAt y)
  let t := a * (s*c)
  have ht : t ≠ 0 := mul_ne_zero ha (mul_ne_zero hs hc')
  have ht' : t ∈ charts (Y.orbitAt y) := ⟨ht,FreeOn.of_basis _ _
    ((map_ne_zero_iff _ hj).mpr ht) (ha'.mul _)⟩
  have hd : s ∣ t := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu : IsUnit (loc K t s) := isUnit_of_dvd_unit (map_dvd _ hd) (loc_unit K t)
  let l := awayLiftAlgHom (loc K t) hu
  have hl : Function.Injective l :=
    Rep.away_injective (show Function.Injective (loc K t) from OrbitOpen.away_injective ht) hu
  refine ⟨t,ht',hd,hu,hl.comp hf,?_⟩
  have hd' : c ∣ t := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hv : IsUnit (loc K t c) := isUnit_of_dvd_unit (map_dvd _ hd') (loc_unit K t)
  have he : l (f b) * l (algebraMap C (Localization.Away s) s ^ n) = loc K t c := by
    rw [← map_mul,hc]
    exact awayLiftAlgHom_algebraMap _ _ _
  have h₁ : IsUnit (l (f b)) := isUnit_of_dvd_unit ⟨_,he.symm⟩ hv
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b,⟨hb,hb'⟩,rfl⟩) h₁

theorem open_rational_iff (hi : Function.Injective (X.orbitAt x))
    (hj : Function.Injective (Y.orbitAt y)) :
    OpenRationalMap X x Y y ↔ DominantEquivariantRationalMap X Y := by
  refine ⟨fun ⟨s,hs,f,hf,_,h⟩ => ⟨s,hs.1,f,hf,h⟩,?_⟩
  rintro ⟨s,hs,f,hf,h⟩
  obtain ⟨t,ht,hd,hu,h₁,h₂⟩ := orbit_shrink_map hi hj hs hf
  refine ⟨t,ht,_,h₁,h₂,?_⟩
  intro D _ _ p hp g hg
  have hps : IsUnit (p s) := isUnit_of_dvd_unit (map_dvd _ hd) hp
  have hgs : IsUnit (Y.point p g s) := isUnit_of_dvd_unit (map_dvd _ hd) hg
  rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,shrink_map hu hp hps,shrink_map hu hg hgs]
  exact h D p hps g hgs

end PhaseTwo.Rep
