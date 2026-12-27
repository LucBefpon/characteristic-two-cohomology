import PhaseTwo.ManuscriptChowTrack
import PhaseTwo.ManuscriptChowFamily

/-!
# The incidence correspondence along a polynomial path
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

open CharTwo.OrbitOpen Polynomial
namespace Motion
variable {m : Motion F R D} {I : Ideal R} {γ : R →ₐ[F] F[X]}
    {u : (R ⧸ I) ⊗[F] D →ₐ[F] B} {t : B} {s : R}

def atPoint (γ : R →ₐ[F] F[X]) (c : F) := (aeval (R := F) c).comp γ

theorem path_eval (c : F) (x : R) (A : Type) [CommRing A] [Algebra F A] :
    aeval (algebraMap F A c) (γ x) = algebraMap F A (atPoint γ c x) :=
  aeval_algHom_apply (Algebra.ofId F A) c (γ x)

theorem path_generated (h : Track (m.ambient I) γ u t s) :
    Generated F (u.comp includeRight) t := by
  intro U ht hd
  refine h.gen U ht ?_
  let y := ((includeLeft : (R ⧸ I) →ₐ[F] (R ⧸ I) ⊗[F] D).comp (Ideal.Quotient.mkₐ F I))
  have hp (p : F[X]) : aeval t p ∈ U :=
    by
      rw [show aeval t p = U.val (aeval (⟨t,ht⟩ : U) p) from aeval_algHom_apply U.val (⟨t,ht⟩ : U) p]
      exact (aeval (⟨t,ht⟩ : U) p).property
  have he : u.comp y = m.act ((aeval t).comp γ) (u.comp includeRight) := by
    rw [← h.comm,ambient,projection,m.natural_rev,m.cancel]
  have hl (a : R ⧸ I) : u (a ⊗ₜ[F] (1 : D)) ∈ U := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective F I a
    change (u.comp y) x ∈ U
    rw [he]
    exact m.inside U _ _ (fun r => hp (γ r)) hd x
  intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ h g => rw [map_add]; exact U.add_mem h g
  | tmul a b =>
    rw [show a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : D)) * ((1 : R ⧸ I) ⊗ₜ[F] b) by
      rw [tmul_mul_tmul,mul_one,one_mul],map_mul]
    exact U.mul_mem (hl a) (hd b)

theorem path_equation (h : Track (m.ambient I) γ u t s) (c : F) :
    Equation (u.comp includeRight) t c (m.pulled I (atPoint γ c)) := by
  let z := atPoint γ c
  let J := m.pulled I z
  obtain ⟨q,hq,ho,_⟩ := m.evaluate_incidence I z
  have hi : q.comp (m.ambient I) = (aeval (algebraMap F (D ⧸ J) c)).comp γ :=
    AlgHom.ext fun x => (ho x).trans (path_eval c x _).symm
  obtain ⟨w,hw,ht⟩ := h.lift q _ hi
  have hz : w (delta t c) = 0 := by rw [map_delta,ht,delta,sub_self]
  refine recognize ?_ w hz (by rw [← AlgHom.comp_assoc,hw,hq])
  intro C _ _ f hf
  rw [map_delta,delta,sub_eq_zero] at hf
  have hp : Over (m.ambient I) z (f.comp u) := by
    intro x
    have hr := DFunLike.congr_fun (track_relation h f) x
    rw [hf,AlgHom.comp_apply (aeval _) γ,path_eval] at hr
    exact hr
  have hv := (m.over_iff _ z (f.comp u)).mp hp
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hx' := DFunLike.congr_fun hv x
  rw [AlgHom.comp_apply _ (Ideal.Quotient.mkₐ F I),show Ideal.Quotient.mkₐ F I x = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero] at hx'
  exact hx'.symm

theorem path_end (h : Track (m.ambient I) γ u t s) (c : F) (hc : atPoint γ c s ≠ 0) :
    EndAt (u.comp includeRight) t c (m.pulled I (atPoint γ c)) :=
  ⟨h.reg c (by rwa [← coe_aeval_eq_eval]),path_equation h c,ring_onto (path_generated h) c⟩

end Motion

end
end PhaseTwo.ManuscriptChow
