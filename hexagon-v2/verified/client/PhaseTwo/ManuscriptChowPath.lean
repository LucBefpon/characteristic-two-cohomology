import PhaseTwo.ManuscriptChowPathFree
import PhaseTwo.ManuscriptChowFace
import PhaseTwo.ManuscriptChowBoundary

/-!
# Endpoint regularity for a polynomial curve in the group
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

open CharTwo.OrbitOpen Polynomial
variable [Algebra F R] [Algebra F A] [Algebra F B]
    {i : R →ₐ[F] A} {γ : R →ₐ[F] F[X]} {u : A →ₐ[F] B} {t : B} {s : R}

structure Track (i : R →ₐ[F] A) (γ : R →ₐ[F] F[X]) (u : A →ₐ[F] B) (t : B) (s : R) : Prop where
  gen : Generated F u t
  comm : u.comp i = (aeval t).comp γ
  lift : ∀ {C : Type} [CommRing C] [Algebra F C] (q : A →ₐ[F] C) (v : C),
    q.comp i = (aeval v).comp γ → ∃ w : B →ₐ[F] C, w.comp u = q ∧ w t = v
  reg : ∀ c : F, (γ s).eval c ≠ 0 → ∀ x, delta t c * x = 0 → x = 0

theorem track_reg [Algebra F[X] B] [IsScalarTower F F[X] B] (ht : algebraMap F[X] B X = t)
    {p : F[X]} {c : F} (hp : p.eval c ≠ 0)
    {x : B} (hx : delta t c*x = 0) (h : ∃ n : ℕ, p^n • x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := h
  let r := p^n
  have hr : r.eval c ≠ 0 := by unfold r;rw [eval_pow]; exact pow_ne_zero _ hp
  have hd : delta t c ∣ algebraMap F[X] B r - algebraMap F B (r.eval c) := by
    rw [← delta_X ht,IsScalarTower.algebraMap_apply F F[X] B,← map_sub]
    exact map_dvd _ X_sub_C_dvd_sub_C_eval
  obtain ⟨y,hy⟩ := hd
  have hz := congrArg (· * x) hy
  have hz' : algebraMap F[X] B r*x = 0 := by rw [← Algebra.smul_def];exact hn
  rw [sub_mul,hz',mul_right_comm (delta t c),hx,zero_mul,zero_sub,neg_eq_zero,
    ← Algebra.smul_def] at hz
  exact (smul_eq_zero.mp hz).resolve_left hr

theorem track_relation {C : Type} [CommRing C] [Algebra F C]
    (h : Track i γ u t s) (w : B →ₐ[F] C) :
    (w.comp u).comp i = (aeval (w t)).comp γ := by
  rw [AlgHom.comp_assoc,h.comm,aeval_algHom,AlgHom.comp_assoc]

theorem track_variables [Algebra F[X] B] [IsScalarTower F F[X] B]
    (ht : algebraMap F[X] B X = t) (U : Subalgebra F B) (hu : t ∈ U) (p : F[X]) :
    algebraMap F[X] B p ∈ U := by
  induction p using Polynomial.induction_on' with
  | add _ _ h g => rw [map_add];exact U.add_mem h g
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,ht]
    exact U.mul_mem (show algebraMap F[X] B (C r) ∈ U from
      IsScalarTower.algebraMap_apply F F[X] B r ▸ U.algebraMap_mem r) (U.pow_mem hu _)

end
end PhaseTwo.ManuscriptChow
