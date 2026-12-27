import PhaseTwo.ManuscriptPicardDepthNormal
import PhaseTwo.OrbitFieldGradedLocalSmooth

/-!
# Splitting the conormal space of a smooth quotient

For a quotient presentation P → A, lift the identity to P / (mI), with
I the equations and m the preimage of a rational point. The difference
of the two maps out of P is a derivation with image I / (mI).
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace Depth

open CharTwo CharTwo.AffineGroup.OrbitRank PhaseTwo.Rep
variable {K R A V : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {n r : ℕ}

def Leibniz (x : R →ₐ[K] K) (d : R →ₗ[K] V) : Prop :=
  ∀ a b : R, d (a*b) = x a • d b + x b • d a

theorem split_conormal {q : R →ₐ[K] A} (hq : Function.Surjective q)
    (hs : InfSmooth K A) (x : A →ₐ[K] K) :
    let I := RingHom.ker q
    let M := RingHom.ker (x.comp q)
    let r := Ideal.Quotient.mkₐ K (M * I)
    ∃ d : R →ₗ[K] R ⧸ (M * I), Leibniz (x.comp q) d ∧
      (∀ a ∈ I, d a = r a) ∧ ∀ u ∈ d.range, ∃ a ∈ I, d a = u := by
  intro I M r
  let π := Ideal.Quotient.liftₐ (M*I) q (fun _ ha => Ideal.mul_le_right ha)
  have hπ : Function.Surjective π := fun a => by
    obtain ⟨b,rfl⟩ := hq a
    exact ⟨r b,rfl⟩
  have him : I ≤ M := fun a ha => by
    change x (q a) = 0
    rw [show q a = 0 from ha,map_zero]
  have hz (a b : R ⧸ (M*I)) (ha : π a = 0) (hb : π b = 0) : a*b = 0 := by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (M*I) a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (M*I) b
    change r u * r v = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (him ha) hb)
  obtain ⟨s,he⟩ := hs π hπ hz (AlgHom.id K A)
  let d := r.toLinearMap - (s.comp q).toLinearMap
  have hd (a : R) : d a = r a - s (q a) := rfl
  have hzero (a : R) : π (d a) = 0 := by
    rw [hd,map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun he (q a)).symm
  have hid (a : R) (ha : a ∈ I) : d a = r a := by
    rw [hd,show q a = 0 from ha,map_zero,sub_zero]
  have hsur (u) (hu : u ∈ d.range) : ∃ a ∈ I, d a = u := by
    obtain ⟨b,rfl⟩ := hu
    obtain ⟨a,ha⟩ := Ideal.Quotient.mkₐ_surjective K (M*I) (d b)
    have hi : a ∈ I := by
      change π (r a) = 0
      rw [show r a = d b from ha,hzero]
    exact ⟨a,hi,(hid _ hi).trans ha⟩
  refine ⟨d,?_,hid,hsur⟩
  have hmul (a b : R) : r a * d b = (x.comp q) a • d b := by
    obtain ⟨u,hu,he⟩ := hsur _ (LinearMap.mem_range_self d b)
    have hm : a - algebraMap K R ((x.comp q) a) ∈ M := by
      change (x.comp q) _ = 0
      rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    rw [←he,hid _ hu,Algebra.smul_def,←r.commutes,← sub_eq_zero,←sub_mul,←map_sub,←map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hm hu)
  intro a b
  rw [←hmul,←hmul]
  have h := hz _ _ (hzero a) (hzero b)
  rw [hd,hd] at h
  rw [hd,map_mul,map_mul,map_mul,hd,hd]
  linear_combination -h

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
