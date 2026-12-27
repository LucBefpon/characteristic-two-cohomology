import SpinCliffordGraph

/-!
# The graph gives a central cover and a lift on the simply connected source
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open PhaseTwo.DerivedCover
attribute [local instance] tensor_finiteType

theorem scalar_map (u : R →+* S) (r : R) :
    (r • (1 : Mat n R)).map u = u r • (1 : Mat n S) := by
  ext i j
  simp [Matrix.one_apply,apply_ite u]

namespace Graph
variable [CharP K 2] [IsAlgClosed K] (π : G.Hom (special K n alt))

theorem point_ext {x y : (Y π).Point R}
    (h : (first π).point x = (first π).point y)
    (k : value ((second π).point x) = value ((second π).point y)) : x = y :=
  Hull.point_inj (both π).range (Product.point_ext G (spinorGL K n) h (value_injective k))

theorem kernel {z : (Y π).Point R} (hz : (first π).point z = 1) :
    ∃ r : R, r^2 = 1 ∧ value ((second π).point z) = r • (1 : Mat n R) := by
  have h := realizes π z
  rw [hz,map_one,map_one] at h
  exact h.kernel

theorem control : KernelControl (first π) := by
  constructor
  · intro T _ _ z hz
    obtain ⟨r,_,hr⟩ := kernel π hz
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply point_ext π
    · rw [map_mul,map_mul,hz,one_mul,mul_one]
    rw [map_mul,map_mul,map_mul,map_mul,hr,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
  intro T _ _ z hz
  obtain ⟨r,hr,hz'⟩ := kernel π hz
  refine ⟨r,hr,point_ext π ?_ ?_⟩
  · rw [CoverCommutator.extend_point,hz,map_one,map_one]
  rw [CoverCommutator.extend_point,value_extend,hz',map_one,map_one]
  exact (scalar_map (atOne K r).toRingHom r).trans (by
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,reduce_unit,one_smul])

variable [Algebra.FiniteType K A]

theorem isogeny (red : G.Reductive) : CentralIsogeny (first π) ∧ (Y π).Reductive := by
  let := red.domain
  let := Closure.finite (both π)
  let := Closure.integral (both π) (Cover.no_finite red)
  have hi : Function.Injective (first π).pull := by
    intro a b h
    apply G.separating_of_reduced
    intro x
    rw [← first_dense π x]
    exact congrArg (Closure.dense (both π) x).eval h
  refine ⟨dominant_isogeny hi (control π),Residual.reductive ?_⟩
  have e := MulEquiv.ofBijective ((first π).point (R := K))
    ⟨(control π).point_injective,fun x => ⟨_,first_dense π x⟩⟩
  exact Residual.no_unipotent_of_bijective (Residual.no_unipotent red)
    e.symm.toMonoidHom e.symm.bijective

theorem ascent (red : G.Reductive) (hc : SimplyConnected G) : Nonempty (Model π) := by
  let := Closure.finite (both π)
  obtain ⟨hπ,hr⟩ := isogeny π red
  obtain ⟨e,he⟩ := hc _ hr hπ
  let σ := (second π).comp e.inv
  refine ⟨⟨fun _ _ _ => value.comp σ.point,fun _ _ => rfl,?_⟩⟩
  intro T _ _ x
  have h := realizes π (e.inv.point x)
  have hk : (first π).point (e.inv.point x) = x := by
    change ((first π).comp e.inv).point x = x
    rw [← he,e.right]
    rfl
  rw [hk] at h
  exact h

#print axioms isogeny
#print axioms ascent
end Graph

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
