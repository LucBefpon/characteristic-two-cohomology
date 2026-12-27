import PhaseTwo.ManuscriptEarlyStabilizerDifferential
import CharTwo.GeoCongruence
import CharTwo.PBWCoordinates

/-! # First-order variations in arbitrary congruence ideals -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Geometric

def delta (ℓ : Module.Dual K R) (g : G.Point R) : A →ₗ[K] K :=
  ℓ.comp (g.eval.toLinearMap - (1 : G.Point R).eval.toLinearMap)

theorem delta_apply (ℓ : Module.Dual K R) (g : G.Point R) (a : A) :
    delta ℓ g a = ℓ (g.eval a - (1 : G.Point R).eval a) := rfl

theorem delta_one (ℓ : Module.Dual K R) :
    delta ℓ (1 : G.Point R) = 0 := by rw [delta,sub_self,LinearMap.comp_zero]

theorem delta_detect {I : Ideal R} {g h : G.Point R}
    (he : ∀ ℓ : Module.Dual K R, (∀ q ∈ I, ℓ q = 0) → delta ℓ g = delta ℓ h) :
    reduce I g = reduce I h := by
  apply reduce_eq.mpr
  intro a
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro L
  let ℓ := L.comp (Ideal.Quotient.mkₐ K I).toLinearMap
  have hℓ (q) (hq : q ∈ I) : ℓ q = 0 := by
    change L (Ideal.Quotient.mk I q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]
  have h := LinearMap.congr_fun (he ℓ hℓ) a
  rw [delta_apply,delta_apply,map_sub,map_sub,sub_left_inj] at h
  change ℓ (_ - _) = _
  rw [map_sub,h,sub_self]

variable {ℓ : Module.Dual K R} {I : Ideal R} {g h : G.Point R}
    (hg : reduce I g = 1) (hℓ : ∀ q ∈ I ^ 2, ℓ q = 0)
include hg hℓ

theorem delta_mul (hh : reduce I h = 1) :
    delta ℓ (g*h) = delta ℓ g + delta ℓ h := by
  ext a
  have hq := hℓ _ (add_first hg hh a)
  rw [map_sub,map_sub,map_add,sub_eq_zero] at hq
  rw [LinearMap.add_apply,delta_apply,delta_apply,delta_apply,map_sub,hq,map_sub,map_sub]
  ring

theorem delta_primitive : Dual.ofLin G (delta ℓ g) ∈ G.lie := by
  have hz (a : A) (ha : a ∈ G.m) : (1 : G.Point R).eval a = 0 := by
    rw [Point.one_eval,(G.mem_m _).mp ha,map_zero]
  have hp : ∀ a ∈ G.m, ∀ b ∈ G.m, delta ℓ g (a*b) = 0 := by
    intro a ha b hb
    have hga := reduce_one hg a
    have hgb := reduce_one hg b
    rw [hz _ ha,sub_zero] at hga
    rw [hz _ hb,sub_zero] at hgb
    rw [delta_apply,map_mul,map_mul,hz _ ha,zero_mul,sub_zero]
    exact hℓ _ (by rw [sq]; exact Ideal.mul_mem_mul hga hgb)
  have he : delta ℓ g 1 = 0 := by rw [delta_apply,map_one,map_one,sub_self,map_zero]
  have h := G.primitive_of_kill_products _ hp
  rw [he,zero_smul,sub_zero] at h
  exact h

def variation (hg : reduce I g = 1) (hℓ : ∀ q ∈ I ^ 2, ℓ q = 0) : G.lie :=
  ⟨_,delta_primitive hg hℓ⟩

theorem variation_in {D : Subgroup (G.Point K)} (hD : g ∈ points D R) :
    variation hg hℓ ∈ subgroupLie D := by
  intro a ha
  have hi : (1 : G.Point R) ∈ points D R := Subgroup.one_mem _
  change ℓ (g.eval a - (1 : G.Point R).eval a) = 0
  rw [(Hull.points D _).mp hD a ha,(Hull.points D _).mp hi a ha,sub_self,map_zero]

theorem variation_action [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    (v : G.lie) (a : A) :
    (G.model.ad v (variation hg hℓ)).val.lin a =
      ℓ (action g (G.scalarLie R v) a - G.scalarLie R v a) := by
  rw [← action_derivative s]
  change delta ℓ g _ = _
  rw [delta_apply,action_coeff,action_coeff,action_one]

end
end PhaseTwo.Manuscript.Stabilizer
