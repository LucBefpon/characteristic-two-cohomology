import SpinCliffordDual
import SpinCliffordRegular

/-!
# Identifying the scalar on a natural family of kernel elements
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

open CharTwo.Symbol.Jets
open DualTest (epsilon)
open scoped TensorProduct

theorem square_product {r s : R} (hr : r^2 = 1) (hs : s^2 = 1) :
    (r*s)^2 = 1 := by rw [mul_pow,hr,hs,one_mul]

theorem square_map {r : R} (h : r^2 = 1) (u : R →+* S) :
    (u r)^2 = 1 := by rw [← map_pow,h,map_one]

/-- A mixed term which would be invisible on a single dual-number test. -/
theorem independent_jets (K : Type) [Field K] [CharP K 2] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (r s : T),
      r^2 = 1 ∧ s^2 = 1 ∧ (r-1)*(s-1) ≠ 0 := by
  let T := DualRing K ⊗[K] DualRing K
  let u : DualRing K →ₐ[K] T := Algebra.TensorProduct.includeLeft
  let v : DualRing K →ₐ[K] T := Algebra.TensorProduct.includeRight
  refine ⟨T,inferInstance,inferInstance,u (unitJet K),v (unitJet K),square_map (S := T) (unitJet_sq K) u.toRingHom,
    square_map (S := T) (unitJet_sq K) v.toRingHom,?_⟩
  rw [unitJet,map_add,map_add,show u 1 = 1 from u.map_one,show v 1 = 1 from v.map_one,add_sub_cancel_left,add_sub_cancel_left]
  change (epsilon K ⊗ₜ[K] (1 : DualRing K)) * ((1 : DualRing K) ⊗ₜ[K] epsilon K) ≠ 0
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  intro he
  let f := (TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (DualTest.slope K K) (DualTest.slope K K))
  have h := congrArg f he
  rw [map_zero] at h
  simp only [f,LinearMap.comp_apply,TensorProduct.map_tmul,epsilon_slope,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul,one_smul] at h
  exact one_ne_zero h

def affineScalar (c : K) (r : R) : R := 1 + (r-1) * algebraMap K R c

theorem affineScalar_product (c : K) {r s : R} (hne : (r-1)*(s-1) ≠ 0)
    (h : affineScalar c (r*s) = affineScalar c r * affineScalar c s) : c = 0 ∨ c = 1 := by
  have he : (c * (c-1)) • ((r-1)*(s-1)) = 0 := by
    rw [Algebra.smul_def,map_mul,map_sub,map_one]
    unfold affineScalar at h
    calc
      _ = (1 + (r-1) * algebraMap K R c) * (1 + (s-1) * algebraMap K R c) -
          (1 + (r*s-1) * algebraMap K R c) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have hc := (smul_eq_zero.mp he).resolve_right hne
  exact (mul_eq_zero.mp hc).imp_right sub_eq_zero.mp

variable [CharP K 2] {π : G.Hom (special K n alt)}

structure Axis (π : G.Hom (special K n alt)) where
  point : ∀ {T : Type} [CommRing T] [Algebra K T] (r : T), r^2 = 1 → G.Point T
  mul : ∀ {T : Type} [CommRing T] [Algebra K T] {r s : T} (hr : r^2 = 1) (hs : s^2 = 1),
    point (r*s) (square_product hr hs) = point r hr * point s hs
  natural : ∀ {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    (u : T →ₐ[K] U) {r : T} (hr : r^2 = 1), Point.extend u (point r hr) =
      point (u r) (square_map hr u.toRingHom)
  kernel : ∀ {T : Type} [CommRing T] [Algebra K T] (x : G.Point T),
    π.point x = 1 ↔ ∃ r : T, ∃ h : r^2 = 1, point r h = x

namespace Axis
variable (a : Axis π)

theorem killed {r : R} (hr : r^2 = 1) : π.point (a.point r hr) = 1 :=
  (a.kernel _).mpr ⟨r,hr,rfl⟩

theorem one (R : Type) [CommRing R] [Algebra K R] :
    a.point (1 : R) (one_pow _) = 1 := by
  let x := a.point (1 : R) (one_pow _)
  have he : x = x*x := by
    have h := a.mul (r := (1 : R)) (s := (1 : R)) (one_pow _) (one_pow _)
    simp only [one_mul] at h
    exact h
  exact mul_left_cancel (he.symm.trans (mul_one x).symm)

variable (m : Model π)

theorem scalar (z : G.Point R) (h : π.point z = 1) :
    ∃ r : R, r^2 = 1 ∧ m.rep R z = r • (1 : Mat n R) := by
  have hu := m.realizes z
  rw [h,map_one] at hu
  exact hu.kernel

theorem coefficient :
    ∃ c : K, ∀ {T : Type} [CommRing T] [Algebra K T] {r : T} (hr : r^2 = 1),
      m.rep T (a.point r hr) = affineScalar c r • (1 : Mat n T) := by
  obtain ⟨t,ht,he⟩ := scalar m _ (a.killed (unitJet_sq K))
  have ho : residue K t = 1 := frobenius_inj K 2
    ((square_map ht (residue K).toRingHom).trans (one_pow _).symm)
  refine ⟨DualTest.slope K K t,?_⟩
  intro T _ _ r hr
  let u := specialize K (r-1) (deviation K hr)
  have hu : u (unitJet K) = r := by
    rw [unitJet,map_add,map_one,specialize_epsilon,add_comm,sub_add_cancel]
  have hu' : Point.extend u (a.point (unitJet K) (unitJet_sq K)) = a.point r hr := by
    rw [a.natural]
    simp only [hu]
  rw [← hu',m.natural,he]
  have hv : u t = affineScalar (DualTest.slope K K t) r := by
    conv => lhs; rw [dual_expand t]
    rw [map_add,map_mul,ho,u.commutes,u.commutes,map_one,specialize_epsilon]
    rfl
  exact (scalar_map u.toRingHom t).trans (congrArg (· • (1 : Mat n T)) hv)

theorem dichotomy :
    (∀ {T : Type} [CommRing T] [Algebra K T] (z : G.Point T), π.point z = 1 → m.rep T z = 1) ∨
    (∀ {T : Type} [CommRing T] [Algebra K T] {r : T} (hr : r^2 = 1),
      m.rep T (a.point r hr) = r • (1 : Mat n T)) := by
  obtain ⟨c,hc⟩ := a.coefficient m
  obtain ⟨T,_,_,r,s,hr,hs,hne⟩ := independent_jets K
  have ht := hc (square_product hr hs)
  rw [a.mul hr hs,map_mul,hc hr,hc hs,smul_mul_assoc,one_mul,smul_smul] at ht
  rcases affineScalar_product c hne (scalar_injective n T ht.symm) with rfl|rfl
  · left
    intro U _ _ z hz
    obtain ⟨v,hv,rfl⟩ := (a.kernel z).mp hz
    rw [hc hv,affineScalar,map_zero,mul_zero,add_zero,one_smul]
  right
  intro U _ _ v hv
  rw [hc hv,affineScalar,map_one,mul_one,add_comm,sub_add_cancel]

end Axis

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
