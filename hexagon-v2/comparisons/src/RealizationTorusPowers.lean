import RealizationSpecialization
import CharTwo.VertexSchemeTorus

/-! # A genuine matrix-unipotence test on the split torus in every extension

On powers of any torus point, regular coefficients are finite sums of
geometric sequences. A nonconstant affine sequence cannot be such a sum.
This excludes a Jordan block of length two in any regular unipotent action.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol Module.End
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [Field C] [Algebra L C]
  {H : AffineGroup L B} {r : ℕ} {T : H.Torus r} {u : H.Point C}

theorem geometric_slope {I : Type} (S : Finset I) (z c : I → C) (a b : C)
    (he : ∀ n : ℕ, a + (n : C)*b = ∑ i ∈ S, c i * z i ^ n) : b = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing a b c with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, z i = 1
    · have e0 := he 0
      have e1 := he 1
      have hx : ∑ i ∈ S, c i * z i ^ 1 = ∑ i ∈ S, c i * z i ^ 0 :=
        Finset.sum_congr rfl fun i hi => by rw [h i hi,one_pow,one_pow]
      rw [hx,← e0,Nat.cast_one,Nat.cast_zero,zero_mul,one_mul,add_zero] at e1
      exact add_left_cancel (e1.trans (add_zero a).symm)
    push Not at h
    obtain ⟨i,hi,hz⟩ := h
    have hz' : (1-z i)*b = 0 := by
      apply ih (S.erase i) (Finset.erase_ssubset hi) (fun j => (z j-z i)*c j) (a+b-z i*a)
      intro n
      calc
        _ = (a+((n+1 : ℕ) : C)*b) - z i*(a+(n : C)*b) := by rw [Nat.cast_add,Nat.cast_one];ring
        _ = ∑ j ∈ S, ((z j-z i)*c j)*z j^n := by
          rw [he,he,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [pow_succ];ring
        _ = _ := by
          rw [← Finset.sum_erase_add _ _ hi,sub_self,zero_mul,zero_mul,add_zero]
    exact (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr (Ne.symm hz))

theorem powers_regular (hu : InSubgroup T.τ.range u) (f : H.Point C → C) (hf : H.Regular f) :
    ∃ (I : Type) (_ : Fintype I) (z c : I → C), ∀ n : ℕ, f (u^n) = ∑ i, c i * z i ^ n := by
  classical
  obtain ⟨m,b,e,he⟩ := hf
  obtain ⟨p,hp⟩ := (Hull.points T.τ.range u).mpr hu
  choose S c hc using fun i => T.regular (b i)
  have ht (i : Fin m) : Hull.π T.τ.range (b i) =
      ∑ a ∈ S i, c i a • T.characterCoord a := by
    apply T.coord_ext
    intro t
    rw [map_sum]
    change (T.τ t).eval (b i) = _
    simp only [hc,map_smul,T.chartPoint_eval,smul_eq_mul]
  let I := (i : Fin m) × ↥(S i)
  refine ⟨I,inferInstance,fun j => p.eval (T.characterCoord j.2.val),
    fun j => e j.1 * algebraMap L C (c j.1 j.2.val),fun n => ?_⟩
  rw [he,← hp,← map_pow,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hom.point_eval,Hull.pull,ht,map_sum,Finset.mul_sum,← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hg := T.characterCoord_groupLike a.val
  rw [map_smul,Algebra.smul_def,← hg.value,map_pow,Units.val_pow_eq_pow_val,hg.value,mul_assoc]

theorem power_fixed {M : Type} [AddCommGroup M] [Module C M] (ρ : Action C (H.Point C) M)
    (hr : ∀ (φ : M →ₗ[C] C) (x : M), H.Regular (fun g => φ (ρ g x)))
    (hu : InSubgroup T.τ.range u) (x : M) (h : (ρ u - 1) ((ρ u - 1) x) = 0) :
    (ρ u - 1) x = 0 := by
  let y := (ρ u - 1) x
  have hy : ρ u y = y := sub_eq_zero.mp h
  have hx : ρ u x = x+y := by
    change ρ u x = x+(ρ u x-x)
    abel
  have he (n : ℕ) : ρ (u^n) x = x+(n:C) • y := by
    induction n with
    | zero => rw [pow_zero,map_one,one_apply_eq_self,Nat.cast_zero,zero_smul,add_zero]
    | succ n ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_add,hx,map_smul,hy,Nat.cast_succ,add_smul,
        one_smul,add_assoc,add_comm y]
  apply (Module.forall_dual_apply_eq_zero_iff C _).mp
  intro φ
  obtain ⟨I,_,z,c,hc⟩ := powers_regular hu _ (hr φ x)
  apply geometric_slope Finset.univ z c (φ x)
  intro n
  rw [← hc,he,map_add,map_smul,smul_eq_mul]

theorem torus_unipotent {M : Type} [AddCommGroup M] [Module C M] (ρ : Action C (H.Point C) M)
    (hi : Function.Injective ρ)
    (hr : ∀ (φ : M →ₗ[C] C) (x : M), H.Regular (fun g => φ (ρ g x)))
    (hu : InSubgroup T.τ.range u) (hn : IsNilpotent (ρ u - 1)) : u = 1 := by
  have h (k : ℕ) (x : M) (hk : ((ρ u - 1)^k) x = 0) : (ρ u - 1) x = 0 := by
    induction k generalizing x with
    | zero => rw [pow_zero,one_apply_eq_self] at hk;rw [hk,map_zero]
    | succ k ih =>
      rw [pow_succ,mul_apply_eq_comp] at hk
      exact power_fixed ρ hr hu x (ih _ hk)
  obtain ⟨k,hk⟩ := hn
  apply hi
  rw [map_one,← sub_eq_zero]
  exact LinearMap.ext fun x => h k x (by rw [hk];rfl)

#print axioms powers_regular
#print axioms torus_unipotent
end PhaseTwo.Manuscript.Forms.Construction
