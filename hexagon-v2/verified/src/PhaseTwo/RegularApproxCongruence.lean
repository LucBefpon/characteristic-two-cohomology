import PhaseTwo.RegularApproxNil

/-!
# Finitely many coefficients suffice for congruence

A regular family of points agreeing with another family modulo I agrees
already modulo a finitely generated subideal. Apply the same criterion to
the multiplication defect of an arbitrary regular map lifting a homomorphism.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}
variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

theorem finite_congruence [Algebra.FiniteType L B] (I : Ideal R)
    {f g : Ω → Y.Point R} (hf : Family v i f) (hg : Family v i g)
    (he : ∀ x, Point.extend (Ideal.Quotient.mkₐ L I) (f x) =
      Point.extend (Ideal.Quotient.mkₐ L I) (g x)) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ U : Ideal R, J ≤ U → ∀ x,
      Point.extend (Ideal.Quotient.mkₐ L U) (f x) =
        Point.extend (Ideal.Quotient.mkₐ L U) (g x) := by
  classical
  obtain ⟨W,hW⟩ := Algebra.FiniteType.out (R := L) (A := B)
  have h (b : W) (x : Ω) : (f x).eval b - (g x).eval b ∈ I :=
    Ideal.Quotient.eq.mp (congrArg (fun z => z.eval b) (he x))
  choose J hJ hj hh using fun b : W =>
    finite_ideal ((values v i).sub_mem (hf b) (hg b)) (h b)
  refine ⟨⨆ b : W, J b,Submodule.fg_iSup J hJ,iSup_le hj,fun U hU x => ?_⟩
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top hW
  intro b hb
  exact Ideal.Quotient.eq.mpr (hU ((le_iSup J (⟨b,hb⟩ : W)) (hh _ x)))

theorem finite_multiplication [Algebra.FiniteType L B] (I : Ideal R)
    {u : X.Point E → Y.Point R} (hu : Family (points X) i u)
    {f : X.Point E →* Y.Point (R ⧸ I)}
    (he : ∀ x, Point.extend (Ideal.Quotient.mkₐ L I) (u x) = f x) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ U : Ideal R, J ≤ U → ∀ x y,
      Point.extend (Ideal.Quotient.mkₐ L U) (u (x*y)) =
        Point.extend (Ideal.Quotient.mkₐ L U) (u x) * Point.extend (Ideal.Quotient.mkₐ L U) (u y) := by
  have ho : Family (pairs X) i (fun _ => (1 : Y.Point R)) := fun b => constant _ _ _
  have hd (s) : Point.extend (Ideal.Quotient.mkₐ L I) (defect u s) =
      Point.extend (Ideal.Quotient.mkₐ L I) (1 : Y.Point R) :=
    (defect_trivial _ he s).trans (map_one _).symm
  obtain ⟨J,hJ,hj,h⟩ := finite_congruence I hu.defect_regular ho hd
  refine ⟨J,hJ,hj,fun U hU x y => ?_⟩
  have ha := h U hU (x,y)
  rw [defect,map_mul,map_mul,map_inv,map_one,mul_inv_eq_one] at ha
  exact ha.symm

end
end PhaseTwo.RegularLift
