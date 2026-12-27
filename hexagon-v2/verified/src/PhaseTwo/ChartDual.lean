import PhaseTwo.ResidualTangent
import PhaseTwo.RepJetInverse

/-!
# The inverse theorem tested on dual numbers

This version permits the source and target to be specified by points
on arbitrary test rings. It is used to differentiate a product chart
at a translated point without choosing coordinates on the group.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open Polynomial

abbrev res (K : Type) [Field K] := DualTest.origin K K
abbrev vel (K : Type) [Field K] := DualTest.slope K K

theorem first_ext {x y : Trunc K 2} (h : res K x = res K y) (k : vel K x = vel K y) : x = y := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) 2 x
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) 2 y
  rw [res,DualTest.origin_cut,DualTest.origin_cut] at h
  rw [vel,slope_cut,slope_cut] at k
  apply cut_eq_iff.mpr
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub,sub_eq_zero]
  interval_cases n
  · exact h
  · exact k

def term (x y : K) : Trunc K 2 := cut K 2 (C x + X * C y)

@[simp] theorem res_term (x y : K) : res K (term x y) = x := by
  rw [res,term,DualTest.origin_cut]
  simp

@[simp] theorem vel_term (x y : K) : vel K (term x y) = y := by
  rw [vel,term,slope_cut]
  simp

theorem scalar_vel (x : K) : vel K (algebraMap K (Trunc K 2) x) = 0 := by
  change slope K K (cut K 2 (C x)) = _
  rw [slope_cut]
  simp

theorem vel_one : vel K (1 : Trunc K 2) = 0 := by
  simpa only [map_one] using scalar_vel (1 : K)

variable {p : R →ₐ[K] K}

theorem constant_tangent (v : tangentSpace p) (x : K) : v.val (algebraMap K R x) = 0 := by
  have h := v.property 1 1
  simp only [one_mul,map_one] at h
  have h₁ : v.val 1 = 0 := (add_eq_left.mp h.symm)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h₁,smul_zero]

def germ (v : tangentSpace p) : R →ₐ[K] Trunc K 2 where
  toFun a := term (p a) (v.val a)
  map_zero' := by apply first_ext <;> simp
  map_one' := by
    apply first_ext
    · simp
    · rw [vel_term,vel_one]
      simpa only [map_one] using constant_tangent v 1
  map_add' x y := by apply first_ext <;> simp
  map_mul' x y := by
    apply first_ext
    · simp
    · rw [vel_term,vel,DualTest.slope_mul,v.property]
      simp only [← show res K = DualTest.origin K K from rfl,
        ← show vel K = DualTest.slope K K from rfl,res_term,vel_term]
  commutes' c := by
    apply first_ext
    · rw [res_term,AlgHom.commutes,AlgHom.commutes]
    · rw [vel_term,constant_tangent,scalar_vel]

theorem germ_res (v : tangentSpace p) : (res K).comp (germ v) = p :=
  AlgHom.ext fun _ => res_term _ _

theorem germ_vel (v : tangentSpace p) (x : R) : vel K (germ v x) = v.val x := vel_term _ _

theorem tangent_of_germ {a : R →ₐ[K] Trunc K 2} (h : (res K).comp a = p) :
    ∃ v : tangentSpace p, germ v = a := by
  subst p
  let v : tangentSpace ((res K).comp a) := ⟨(vel K).comp a.toLinearMap,fun x y => by
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,vel,DualTest.slope_mul]
    rfl⟩
  exact ⟨v,AlgHom.ext fun x => first_ext (res_term _ _) (germ_vel v x)⟩

def FirstLift (f : R →ₐ[K] B) (u : B →ₐ[K] K) : Prop :=
  ∀ a : R →ₐ[K] Trunc K 2, (res K).comp a = u.comp f →
    ∃! b : B →ₐ[K] Trunc K 2, (res K).comp b = u ∧ b.comp f = a

theorem smooth_jet {f : R →ₐ[K] B} {u : B →ₐ[K] K} (hs : InfSmooth K B)
    (h : FirstLift f u) : JetAt f u := by
  apply jet_inverse hs
  constructor
  · intro v w he
    have hf : (germ w).comp f = (germ v).comp f := by
      apply AlgHom.ext
      intro x
      exact congrArg (term _) (LinearMap.congr_fun (congrArg Subtype.val he.symm) x)
    have e := (h ((germ v).comp f) (by rw [← AlgHom.comp_assoc,germ_res])).unique
      (y₁ := germ v) (y₂ := germ w) ⟨germ_res _,rfl⟩ ⟨germ_res _,hf⟩
    exact Subtype.ext (LinearMap.ext fun x => by rw [← germ_vel,← germ_vel,e])
  intro v
  obtain ⟨b,⟨hb,hbf⟩,_⟩ := h (germ v) (germ_res v)
  obtain ⟨w,rfl⟩ := tangent_of_germ hb
  refine ⟨w,Subtype.ext (LinearMap.ext fun x => ?_)⟩
  rw [differential_apply,← germ_vel,← germ_vel,← hbf,AlgHom.comp_apply]

end
end PhaseTwo.Chart
