import CanonicalOrbitDuality

/-!
# Finite ordinary degree pieces without regularity

Modulo the m-th powers of the variables the image of the polynomial ring
is integral over the field. Projection below m d kills this entire ideal.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Vertex CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality MvPolynomial
set_option autoImplicit false

variable {R K σ : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {r : σ → R} {d m : ℕ}
    (L : Internal U) (hs : Free.System K (Degree U) d r)

include hs in
theorem finite_power (hm : 0 < m) : Module.Finite K (R ⧸ powerIdeal r Finset.univ m) := by
  let I := powerIdeal r Finset.univ m
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) r).commutes c).symm)
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  apply finite_of_integral_quotient_image (K := K) (A := MvPolynomial σ K) I
  intro p
  change IsIntegral K (Ideal.Quotient.mk I (aeval r p))
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,Ideal.Quotient.mk_algebraMap]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X]
    apply hp.mul
    apply IsIntegral.of_pow hm
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr
      (show r i ^ m ∈ I from generator_mem (fun i => r i ^ m) (Finset.mem_univ i))]
    exact isIntegral_zero

include L hs in
theorem finite_piece (i : ℤ) : Module.Finite K (U.space i) := by
  let m := i.toNat+1
  have hm : 0 < m := Nat.succ_pos _
  have hi : i < (m:ℤ)*d := by
    have he := Nat.le_mul_of_pos_right m hs.pos
    rw [← Nat.cast_mul]
    unfold m at *
    omega
  let I := powerIdeal r Finset.univ m
  let := finite_power hs hm
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.comp (U.space i).subtype
  apply Module.Finite.of_injective f
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  change Ideal.Quotient.mk I a.val = 0 at ha
  obtain ⟨b,hb⟩ := generated_sum (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  apply Subtype.ext
  change a.val = 0
  rw [← L.fixed a.property,hb,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [L.times (L.power (hs.degree k) m),
    L.positive (sub_neg.mpr hi) (L.homogeneous _ _),mul_zero]

#print axioms CanonicalOrbit.finite_piece

end
end CanonicalOrbit
