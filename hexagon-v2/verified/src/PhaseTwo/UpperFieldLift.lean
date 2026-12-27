import PhaseTwo.UpperFieldPolynomial

/-! # Polynomial lifts of paths going through the identity -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup Polynomial
set_option autoImplicit false
set_option maxHeartbeats 110000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

def zeroValue (K R : Type) [Field K] [CommRing R] [Algebra K R] : R[X] →ₐ[K] R where
  toRingHom := constantCoeff
  commutes' c := by
    change (C (algebraMap K R c)).coeff 0 = _
    rw [coeff_C_zero]

theorem at_zero (p : R[X]) : zeroValue K R p = p.coeff 0 := rfl

theorem zero_constant (x : G.Point R) :
    Point.extend (zeroValue K R) (Point.extend (CAlgHom (R := K)) x) = x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change (C (x.eval a)).coeff 0 = x.eval a
  rw [coeff_C_zero]

theorem zero_natural (π : R →ₐ[K] S) (x : G.Point R[X]) :
    Point.extend (zeroValue K S) (Point.extend (mapAlgHom π) x) =
      Point.extend π (Point.extend (zeroValue K R) x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change ((x.eval a).map π.toRingHom).coeff 0 = π ((x.eval a).coeff 0)
  rw [coeff_map]
  rfl

theorem constant_natural (π : R →ₐ[K] S) (x : G.Point R) :
    Point.extend (mapAlgHom π) (Point.extend (CAlgHom (R := K)) x) =
      Point.extend CAlgHom (Point.extend π x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change (C (x.eval a)).map π.toRingHom = C (π (x.eval a))
  rw [map_C]
  rfl

theorem path_lift (s : G.Smooth) (π : R →ₐ[K] S) (hp : Function.Surjective π)
    (sq : ∀ x y : R, π x = 0 → π y = 0 → x * y = 0)
    (x : G.Point S[X]) (h : Point.extend (zeroValue K S) x = 1) :
    ∃ y : G.Point R[X], Point.extend (mapAlgHom π) y = x ∧
      Point.extend (zeroValue K R) y = 1 := by
  have ho : Function.Surjective (mapAlgHom π) := map_surjective π.toRingHom hp
  obtain ⟨f,hf⟩ := s (mapAlgHom π) ho (square_polynomial π sq) x.eval
  let y : G.Point R[X] := ⟨f⟩
  have he : Point.extend (mapAlgHom π) y = x := Point.ext hf
  let z := Point.extend (zeroValue K R) y
  have hz : Point.extend π z = 1 := by
    rw [show z = Point.extend (zeroValue K R) y from rfl,← zero_natural,he,h]
  refine ⟨y * (Point.extend CAlgHom z)⁻¹,?_,?_⟩
  · rw [map_mul,map_inv,constant_natural,hz,map_one,inv_one,mul_one,he]
  rw [map_mul,map_inv,zero_constant]
  exact mul_inv_cancel _

end PhaseTwo.UpperField
