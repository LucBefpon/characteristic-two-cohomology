import PhaseTwo.EtaleNeighborhoodDiagonalTest
import PhaseTwo.EtaleNeighborhoodJacobian

/-! # Unique square-zero lifting in identity-Jacobian coordinates -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open MvPolynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}


theorem variation [CharP R 2] (Q : Fin n → MvPolynomial (Fin n) R)
    (a b : MvPolynomial (Fin n) R →ₐ[R] S)
    (h : ∀ i, (b (X i) - a (X i))^2 = 0) (i : Fin n) :
    b (equation Q i) - a (equation Q i) = b (X i) - a (X i) := by
  let x := fun j => a (X j)
  let v := fun j => b (X j) - a (X j)
  have ha : aeval x = a := MvPolynomial.algHom_ext fun j => aeval_X _ _
  have hb : aeval (x + v) = b := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X,Pi.add_apply]
    exact add_sub_cancel _ _
  exact (show _ from by
    have hh := first_variation Q x v h i
    rw [ha,hb] at hh
    exact hh)

theorem equations_unique [CharP R 2] (Q : Fin n → MvPolynomial (Fin n) R)
    (I : Ideal S) (hi : I^2 = ⊥) (a b : equations Q →ₐ[R] S)
    (h : (Ideal.Quotient.mkₐ R I).comp a = (Ideal.Quotient.mkₐ R I).comp b) :
    a = b := by
  let J := Ideal.span (Set.range (equation Q))
  let p := Ideal.Quotient.mkₐ R J
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  have hu (j : Fin n) : (a.comp p (X j) - b.comp p (X j))^2 = 0 := by
    have hmem : a.comp p (X j) - b.comp p (X j) ∈ I :=
      Ideal.Quotient.eq.mp (DFunLike.congr_fun h (p (X j)))
    exact Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow hmem 2)
  have he : p (equation Q i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have hv := variation Q (b.comp p) (a.comp p) hu i
  rw [AlgHom.comp_apply,AlgHom.comp_apply,he,map_zero,map_zero,sub_self] at hv
  exact sub_eq_zero.mp hv.symm

theorem equations_lift [CharP R 2] (Q : Fin n → MvPolynomial (Fin n) R)
    (I : Ideal S) (hi : I^2 = ⊥) (u : equations Q →ₐ[R] S ⧸ I) :
    ∃ b, (Ideal.Quotient.mkₐ R I).comp b = u := by
  let J := Ideal.span (Set.range (equation Q))
  let p := Ideal.Quotient.mkₐ R J
  let q := Ideal.Quotient.mkₐ R I
  choose x hx using fun i => Ideal.Quotient.mkₐ_surjective R I (u (p (X i)))
  let a := aeval (R := R) x
  have ha : q.comp a = u.comp p := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,show a (X j) = x j from aeval_X _ _]
    exact hx j
  let v := fun i => -a (equation Q i)
  have hv (i : Fin n) : v i ∈ I := by
    have he : p (equation Q i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    apply I.neg_mem
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (q.comp a) (equation Q i) = 0
    rw [ha,AlgHom.comp_apply,he,map_zero]
  have hv' (i : Fin n) : v i ^ 2 = 0 :=
    Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow (hv i) 2)
  let c := aeval (R := R) (x + v)
  have he : J ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hc : c (equation Q i) - a (equation Q i) = -a (equation Q i) :=
      first_variation Q x v hv' i
    exact (sub_eq_iff_eq_add.mp hc).trans (neg_add_cancel _)
  refine ⟨Ideal.Quotient.liftₐ J c (fun _ h => he h),Ideal.Quotient.algHom_ext R ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  change q (c (X i)) = u (p (X i))
  rw [show c (X i) = (x + v) i from aeval_X _ _,Pi.add_apply,map_add,
    show q (v i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hv i),add_zero]
  exact hx i

theorem squareZero_equations [CharP R 2] (Q : Fin n → MvPolynomial (Fin n) R) :
    SquareZero R (equations Q) :=
  fun _ _ _ I hi => ⟨fun _ _ => equations_unique Q I hi _ _,equations_lift Q I hi⟩


end
end PhaseTwo.EtaleNeighborhood
