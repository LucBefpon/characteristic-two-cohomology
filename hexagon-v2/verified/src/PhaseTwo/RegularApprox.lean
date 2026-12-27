import PhaseTwo.RegularApproxCongruence

/-!
# Reducing a nil lifting problem to a nilpotent one

Lift the underlying family by smoothness. Finitely many coefficients of
the two errors, projection and multiplication, then give a single smaller
ideal. The resulting map is a regular homomorphism over that quotient.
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

theorem approximate [Algebra.FiniteType L B] [Algebra.FiniteType L C]
    (hs : Y.Smooth) (π : Y.Hom G) (i : E →+* R) (I : Ideal R)
    (hn : ∀ x ∈ I, IsNilpotent x) (g : X.Point E →* G.Point R)
    (hg : Family (points X) i g) (f : X.Point E →* Y.Point (R ⧸ I))
    (hf : Family (points X) ((Ideal.Quotient.mkₐ L I).toRingHom.comp i) f)
    (he : ∀ x, π.point (f x) = Point.extend (Ideal.Quotient.mkₐ L I) (g x)) :
    ∃ (J : Ideal R) (hJI : J ≤ I), IsNilpotent J ∧ ∃ z : X.Point E →* Y.Point (R ⧸ J),
      Family (points X) ((Ideal.Quotient.mkₐ L J).toRingHom.comp i) z ∧
      (∀ x, π.point (z x) = Point.extend (Ideal.Quotient.mkₐ L J) (g x)) ∧
      ∀ x, Point.extend (Ideal.Quotient.factorₐ L hJI) (z x) = f x := by
  let q := Ideal.Quotient.mkₐ L I
  obtain ⟨u,hu,he'⟩ := family_lift_nil (points X) i hs (q := q)
    (Ideal.Quotient.mkₐ_surjective L I)
    (fun x hx => hn x (Ideal.Quotient.eq_zero_iff_mem.mp hx)) hf
  have hproj (x) : Point.extend q (π.point (u x)) = Point.extend q (g x) := by
    change π.point (Point.extend q (u x)) = _
    rw [he',he]
  obtain ⟨J,hJ,hj,hp⟩ := finite_congruence I (hu.project π) hg hproj
  obtain ⟨T,hT,ht,hm⟩ := finite_multiplication I hu he'
  let W := J ⊔ T
  have hw : W ≤ I := sup_le hj ht
  have hnil : IsNilpotent W := CoverField.nil_ideal (Submodule.FG.sup hJ hT)
    (fun x hx => mem_nilradical.mpr (hn x (hw hx)))
  let r := Ideal.Quotient.mkₐ L W
  let z : X.Point E →* Y.Point (R ⧸ W) :=
    { toFun := fun x => Point.extend r (u x)
      map_mul' := hm W le_sup_right
      map_one' := by
        have h := hm W le_sup_right 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm) }
  exact ⟨W,hw,hnil,z,hu.reduce r,hp W le_sup_left,he'⟩

end
end PhaseTwo.RegularLift
