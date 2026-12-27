import PhaseTwo.ManuscriptEarlyLocalPowerSeries

/-! # Polynomial truncations of arbitrary power series over the completed coefficient ring -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}
open MvPolynomial
variable (x : A →ₐ[K] K) {n : ℕ}
local notation "Ix" => Fin n
local notation "Poly" => MvPolynomial Ix A
local notation "Dg" => (Ix →₀ ℕ)
local notation "Xo" => Multiplicity.origin x n

variable {x}

theorem jet_ext_coeff {p q : Poly} {t : ℕ}
    (h : ∀ d : Dg, ∀ r : ℕ, r + d.degree = t →
      jet x r (p.coeff d) = jet x r (q.coeff d)) : jet (Xo) t p = jet (Xo) t q := by
  apply (jet_eq _ _ _ _).mpr
  apply of_order_coeff
  intro d
  by_cases k : d.degree ≤ t
  · rw [show t+1 - d.degree = t - d.degree + 1 by omega,AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]
    exact (jet_eq _ _ _ _).mp (h d _ (Nat.sub_add_cancel k))
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero,Ideal.one_eq_top]
  trivial

def trunc (F : MvPowerSeries Ix (completion x)) (t : ℕ) : Poly :=
  ∑ d ∈ (Finsupp.finite_of_degree_le (σ := Fin n) t).toFinset,
    monomial d (reprAt (MvPowerSeries.coeff d F) t)

theorem trunc_coeff (F : MvPowerSeries Ix (completion x)) {t : ℕ} {d : Dg}
    (hd : d.degree ≤ t) : (trunc F t).coeff d = reprAt (MvPowerSeries.coeff d F) t := by
  classical
  have hm : d ∈ (Finsupp.finite_of_degree_le (σ := Fin n) t).toFinset :=
    by rw [Set.Finite.mem_toFinset]; exact hd
  rw [trunc,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem d hm]
  · rw [coeff_monomial,ite_eq_left rfl]
  intro u _ h
  rw [coeff_monomial,ite_eq_right h]

def gather (F : MvPowerSeries Ix (completion x)) : completion (Xo) :=
  ⟨fun t => jet (Xo) t (trunc F t),by
    intro i j h
    rw [cut_jet]
    apply jet_ext_coeff
    intro d r hd
    rw [trunc_coeff F (show d.degree ≤ j by omega),trunc_coeff F (show d.degree ≤ i by omega)]
    exact (restrict_repr (reprAt_jet _ _) (by omega)).trans
      (restrict_repr (reprAt_jet _ _) (by omega)).symm⟩

theorem gather_inverse (F : MvPowerSeries Ix (completion x)) : series x n (gather F) = F := by
  apply MvPowerSeries.ext
  intro d
  apply ext_jet
  intro r
  let t := r+d.degree
  have h : jet (Xo) t (trunc F t) = (gather F).val t := rfl
  change projectJet x r (MvPowerSeries.coeff d (expand (gather F))) = _
  rw [expand_coeff h d r le_rfl,trunc_coeff F (show d.degree ≤ t by dsimp [t]; omega)]
  exact restrict_repr (reprAt_jet _ _) (by dsimp [t]; omega)

theorem series_injective (x : A →ₐ[K] K) (n : ℕ) : Function.Injective (series x n) := by
  intro a b h
  apply ext_jet
  intro r
  change a.val r = b.val r
  rw [← reprAt_jet a r,← reprAt_jet b r]
  apply jet_ext_coeff
  intro d t hd
  rw [← expand_coeff (reprAt_jet a r) d t hd.le,← expand_coeff (reprAt_jet b r) d t hd.le]
  exact congrArg (fun F => projectJet x t (MvPowerSeries.coeff d F)) h

def seriesIso (x : A →ₐ[K] K) (n : ℕ) :
    completion (Multiplicity.origin x n) ≃ₐ[K] MvPowerSeries (Fin n) (completion x) :=
  AlgEquiv.ofBijective (series x n) ⟨series_injective x n,fun F => ⟨_,gather_inverse F⟩⟩

end Formal

end
end PhaseTwo.Manuscript.Local
