import PhaseTwo.ManuscriptChowCylinder
import PhaseTwo.ManuscriptChowSurvive

/-!
# A singular-vector family realizes a point with multiplicity one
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

variable {z : R →ₐ[F] F} {o : D →ₐ[F] F} {a b : F}

theorem transverse_path [IsDomain D] [Algebra.FiniteType F D] (hd : Algebra.trdeg F D = 3)
    (U V : Fin 4 → R) (h : quad a b U V = 0)
    (he : m.pulled (Ideal.span (Set.range U)) z = RingHom.ker o)
    (hv : o (m.translated z (V 0)) = 1) (hz : atPoint γ 0 = z) :
    m.Through (localPart (o.comp (m.translated z)) (Ideal.span (Set.range U))) γ o := by
  let d : D →ₐ[F] D[X] := CAlgHom
  let c := X (R := D)
  let f := m.act ((aeval c).comp γ) d
  let p := evaluate F (0 : D)
  have pd : p.comp d = AlgHom.id F D := AlgHom.ext fun x => aeval_C _ x
  have pc : p c = 0 := aeval_X _
  have pf : p.comp f = m.translated z := by
    unfold f translated
    rw [m.natural,pd]
    have he' : p.comp ((aeval c).comp γ) = (Algebra.ofId F D).comp z := by
      rw [← AlgHom.comp_assoc,← aeval_algHom,pc,← hz]
      apply AlgHom.ext
      intro x
      have h₀ := path_eval (γ := γ) 0 x D
      rw [map_zero] at h₀
      exact h₀
    rw [he']
  obtain ⟨P,hP,hM,hx,hk⟩ := cut_norm hd o f U V h (by rw [pf];exact he)
    ((congrArg o (DFunLike.congr_fun pf (V 0))).trans hv)
  let q := Ideal.Quotient.mkₐ F P
  let v := Ideal.Quotient.liftₐ P (o.comp p) (fun _ h => hM h)
  have hh : v.comp q = o.comp p := rfl
  refine ⟨_,inferInstance,inferInstance,inferInstance,q.comp d,q c,v,
    fun he => hx (Ideal.Quotient.eq_zero_iff_mem.mp he),?_,?_,?_⟩
  · change o (p c) = 0
    rw [pc,map_zero]
  · rw [← AlgHom.comp_assoc,hh,AlgHom.comp_assoc,pd,AlgHom.comp_id]
  intro x hy
  have he' : (o.comp (evaluate F (0 : D))).comp f = o.comp (m.translated z) := by
    rw [AlgHom.comp_assoc,pf]
  have hqx : q (f x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hk x (by rw [he'];exact hy))
  have hqf : q.comp f = m.act ((aeval (q c)).comp γ) (q.comp d) := by
    unfold f
    rw [m.natural,← AlgHom.comp_assoc,← aeval_algHom]
  rw [RingHom.mem_ker,← hqf]
  exact hqx

theorem local_image (I : Ideal R) (h : m.pulled I z = RingHom.ker o) :
    m.pulled (localPart (o.comp (m.translated z)) I) z = RingHom.ker o := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    exact localPart_le (o.comp (m.translated z))
      (fun x hx => h.le (Ideal.mem_map_of_mem (m.translated z) hx)) le_rfl
  exact h.ge.trans (Ideal.map_mono (le_localPart _ _))

end Motion

end
end PhaseTwo.ManuscriptChow
