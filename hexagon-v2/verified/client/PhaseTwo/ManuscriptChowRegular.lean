import PhaseTwo.ManuscriptChowFamily

/-!
# A simple fiber with a nonconstant branch has no parameter torsion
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

theorem no_torsion [IsNoetherianRing A] {t : A}
    (h : ∀ y, ∀ n : ℕ, t^n*y = 0 → t ∣ y) : ∀ x, t*x = 0 → x = 0 := by
  let W : ℕ →o Ideal A := {
    toFun := fun n => residual ⊥ (t^n)
    monotone' := by
      intro i j he x hx
      obtain ⟨u,hu⟩ := pow_dvd_pow t he
      change t^j*x = 0
      rw [hu,mul_right_comm,show t^i*x = 0 from hx,zero_mul] }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) W
  intro x hx
  have hpow (m : ℕ) : t^m ∣ x := by
    induction m with
    | zero => rw [pow_zero];exact one_dvd _
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      have hzero : t^(m+1)*y = 0 := by rw [pow_succ',mul_assoc,← hy,hx]
      obtain ⟨w,hw⟩ := h y _ hzero
      exact ⟨w,by rw [hy,hw,pow_succ,mul_assoc]⟩
  obtain ⟨y,hy⟩ := hpow n
  have hm : y ∈ W (n+1) := by
    change t^(n+1)*y = 0
    rw [pow_succ',mul_assoc,← hy,hx]
  rw [← hn _ (Nat.le_succ n)] at hm
  exact hy.trans (show t^n*y = 0 from hm)

theorem regular_at_zero [Algebra.FiniteType F D] [IsDomain B]
    {r : D →ₐ[F] A} {t : A} {o : D →ₐ[F] F} (g : Generated F r t)
    (e : Equation r t 0 (RingHom.ker o))
    (q : A →ₐ[F] B) (w : B →ₐ[F] F) (hv : w.comp (q.comp r) = o)
    (hn : q t ≠ 0) (hw : w (q t) = 0) :
    EndAt r t 0 (RingHom.ker o) := by
  let := finite_generated g
  let := Algebra.FiniteType.isNoetherianRing F A
  refine ⟨?_,e,ring_onto g _⟩
  rw [delta,map_zero,sub_zero]
  apply no_torsion
  intro y n hy
  have hq : q y = 0 := by
    have hm := congrArg q hy
    rw [map_mul,map_pow,map_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n hn)
  obtain ⟨x,hx⟩ := ring_onto g 0 y
  rw [delta,map_zero,sub_zero] at hx
  have hz := map_dvd w (map_dvd q hx)
  rw [hw,map_sub,hq,map_sub,map_zero,zero_dvd_iff,zero_sub,neg_eq_zero] at hz
  have ho : x ∈ RingHom.ker o := by
    rw [RingHom.mem_ker,← hv];exact hz
  have hd := (e x).mp ho
  rw [delta,map_zero,sub_zero] at hd
  exact (dvd_sub_left hd).mp hx

end
end PhaseTwo.ManuscriptChow
