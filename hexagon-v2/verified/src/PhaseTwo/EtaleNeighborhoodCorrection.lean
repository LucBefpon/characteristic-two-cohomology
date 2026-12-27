import PhaseTwo.EtaleNeighborhoodSection

/-! # Equations generating the kernel after one localization -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open MvPolynomial
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}


def equation (Q : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :=
  X i - evenSub R n (Q i)

theorem first_order_even [CharP R 2] (h : Splits R S)
    (p : MvPolynomial (Fin n) R →ₐ[R] S) (hp : Function.Surjective p)
    {J : Ideal (MvPolynomial (Fin n) R)} (hj : J ≤ RingHom.ker p)
    (h₂ : (RingHom.ker p)^2 ≤ J) :
    ∃ s : S →ₐ[R] MvPolynomial (Fin n) R ⧸ J,
      (Ideal.Quotient.mkₐ R J).comp (evenSub R n) = (s.comp p).comp (evenSub R n) := by
  obtain ⟨s,hs⟩ := first_order_section h p hp hj h₂
  let z := Ideal.Quotient.mkₐ R J
  refine ⟨s,MvPolynomial.algHom_ext fun i => ?_⟩
  obtain ⟨y,hy⟩ := Ideal.Quotient.mkₐ_surjective R J (s (p (X i)))
  have hzero : (y - X i) ∈ RingHom.ker p := by
    rw [RingHom.mem_ker,map_sub,hs (X i) y hy,sub_self]
  have he : z ((y - X i)^2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h₂
    rw [pow_two,pow_two]
    exact Ideal.mul_mem_mul hzero hzero
  have hpow : y^2 = (y - X i)^2 + X i ^ 2 := by rw [← CharTwo.add_sq,sub_add_cancel]
  change z (evenSub R n (X i)) = s (p (evenSub R n (X i)))
  rw [show evenSub R n (X i) = X i ^ 2 from aeval_X _ _,map_pow p,map_pow s,
    ← hy,← map_pow,hpow,map_add,he,zero_add]

theorem cut_equations [CharP R 2] [IsNoetherianRing R] (h : Splits R S)
    (p : MvPolynomial (Fin n) R →ₐ[R] S) (hp : Function.Surjective p)
    {Q : Fin n → MvPolynomial (Fin n) R} (hq : ∀ i, p (equation Q i) = 0) :
    ∃ t, p t = 1 ∧ ∀ a, p a = 0 → t * a ∈ Ideal.span (Set.range (equation Q)) := by
  let I := RingHom.ker p
  let L := Ideal.span (Set.range (equation Q))
  have hL : L ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hq i
  let J := L ⊔ I^2
  have hj : J ≤ I := sup_le hL (Ideal.pow_le_self (by decide))
  obtain ⟨s,hs⟩ := first_order_even h p hp hj le_sup_right
  let z := Ideal.Quotient.mkₐ R J
  have he : z = s.comp p := by
    apply MvPolynomial.algHom_ext
    intro i
    have hx : z (X i) = z (evenSub R n (Q i)) :=
      Ideal.Quotient.eq.mpr (show equation Q i ∈ J from
        Submodule.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩))
    have hq' : p (X i) = p (evenSub R n (Q i)) := sub_eq_zero.mp
      ((map_sub _ _ _).symm.trans (hq i))
    exact hx.trans ((DFunLike.congr_fun hs (Q i)).trans (congrArg s hq'.symm))
  have hsub : I ≤ L ⊔ I • I := by
    intro a ha
    have hzero : z a = 0 := by rw [he,AlgHom.comp_apply,show p a = 0 from ha,map_zero]
    have ha' : a ∈ L ⊔ I^2 := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    rw [pow_two] at ha'
    exact ha'
  obtain ⟨t,ht,hcut⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Ideal.fg_of_isNoetherianRing I) le_rfl hsub
  have ht' : p (t-1) = 0 := ht
  rw [map_sub,map_one,sub_eq_zero] at ht'
  exact ⟨t,ht',fun a ha => hcut (Submodule.smul_mem_pointwise_smul a t I ha)⟩


end
end PhaseTwo.EtaleNeighborhood
