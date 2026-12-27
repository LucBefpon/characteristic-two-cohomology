import PhaseTwo.ManuscriptChowRegular
import PhaseTwo.ManuscriptChowPullback

/-!
# Computing a transverse pullback by a single moving path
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

def Through (m : Motion F R D) (I : Ideal R) (γ : R →ₐ[F] F[X]) (o : D →ₐ[F] F) :=
  ∃ (L : Type) (_ : CommRing L) (_ : Algebra F L) (_ : IsDomain L)
    (d : D →ₐ[F] L) (x : L) (v : L →ₐ[F] F),
    x ≠ 0 ∧ v x = 0 ∧ v.comp d = o ∧ I ≤ RingHom.ker (m.act ((aeval x).comp γ) d)

theorem path_start [Algebra.FiniteType F D] {o : D →ₐ[F] F}
    (h : Track (m.ambient I) γ u t s) (ht : m.Through I γ o)
    (he : m.pulled I (atPoint γ 0) = RingHom.ker o) :
    EndAt (u.comp includeRight) t 0 (RingHom.ker o) := by
  obtain ⟨L,_,_,_,d,x,v,hx,hv,hvo,hi⟩ := ht
  let y := m.act ((aeval x).comp γ) d
  let a := Ideal.Quotient.liftₐ I y (fun _ hp => hi hp)
  let f := Algebra.TensorProduct.lift a d (fun _ _ => Commute.all _ _)
  have fl : f.comp includeLeft = a := by
    apply AlgHom.ext
    intro z
    change f (z ⊗ₜ[F] (1 : D)) = a z
    simp only [f,lift_tmul,map_one,mul_one]
  have fr : f.comp includeRight = d := by
    apply AlgHom.ext
    intro z
    change f ((1 : R ⧸ I) ⊗ₜ[F] z) = d z
    simp only [f,lift_tmul,map_one,one_mul]
  have hf : f.comp (m.ambient I) = (aeval x).comp γ := by
    rw [ambient,projection,m.natural_rev,← AlgHom.comp_assoc f,fl,fr]
    exact m.inverse _ _
  obtain ⟨q,hq,hqt⟩ := h.lift f x hf
  have e := path_equation h 0
  rw [he] at e
  refine regular_at_zero (path_generated h) e q v ?_ ?_ ?_
  · rw [← AlgHom.comp_assoc q,hq,fr,hvo]
  · rwa [hqt]
  rwa [hqt]

theorem transverse [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]
    {S : Paths F R} {z : R →ₐ[F] F} {o : D →ₐ[F] F} {y : CH₀ F D}
    (hz : z ∈ S.points) (ho : Module.Finite F (D ⧸ RingHom.ker o))
    (he : m.pulled I z = RingHom.ker o)
    (ht : ∀ γ : R →ₐ[F] F[X], atPoint γ 0 = z → m.Through I γ o)
    (hy : m.Value S I y) :
    y = pointClass F _ ho := by
  obtain ⟨s,hs,hg⟩ := m.generic_track I
  have h : Usually S (fun w => w s ≠ 0) := ⟨s,hs,fun _ _ h => h⟩
  obtain ⟨w,hw,⟨hfin,hval⟩,hsw⟩ := (hy.both h).get
  obtain ⟨γ,h₀,h₁⟩ := S.connect z hz w hw
  obtain ⟨B,_,_,u,t,p⟩ := track hg γ
  have hj : Joined F (RingHom.ker o) (m.pulled I w) := by
    rw [← h₁]
    exact ⟨B,inferInstance,inferInstance,u.comp includeRight,t,path_generated p,
      path_start p (ht γ h₀) (by rw [h₀,he]),path_end p 1 (h₁.symm ▸ hsw)⟩
  exact hval.symm.trans (cl_family F (zeroBounds F D) _ _ ho hfin hj).symm

end Motion

end
end PhaseTwo.ManuscriptChow
