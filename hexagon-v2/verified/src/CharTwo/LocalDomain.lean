import CharTwo.LocalGrading

/-!
# Separation and the local domain criterion

A separated filtration whose associated graded ring is a domain
makes the filtered ring itself a domain. Separation of the localized
cochain filtration follows from its uniform comparison with powers
and the Krull intersection theorem.
-/
namespace CharTwo.Local
noncomputable section
open Symbol

variable {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]

theorem exact_order (h : ⨅ n, W n = ⊥) {x : R} (hx : x ≠ 0) :
    ∃ n, x ∈ W n ∧ x ∉ W (n+1) := by
  classical
  have hex : ∃ n, x ∉ W n := by
    by_contra! h'
    exact hx (Ideal.mem_bot.mp (h ▸ Ideal.mem_iInf.mpr h'))
  have hn : Nat.find hex ≠ 0 := by
    intro he
    exact Nat.find_spec hex (he.symm ▸ mem_zero W x)
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · exact not_not.mp (Nat.find_min hex (by omega))
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex

theorem domain_of_graded [Nontrivial R] (h : ⨅ n, W n = ⊥) [IsDomain (Gr W)] : IsDomain R := by
  suffices NoZeroDivisors R from NoZeroDivisors.to_isDomain R
  constructor
  intro x y he
  by_contra! hne
  obtain ⟨i, hi, hi'⟩ := exact_order W h hne.1
  obtain ⟨j, hj, hj'⟩ := exact_order W h hne.2
  have hx := (term_eq_zero_iff W hi).not.mpr hi'
  have hy := (term_eq_zero_iff W hj).not.mpr hj'
  apply mul_ne_zero hx hy
  rw [term_mul, term_eq_zero_iff, he]
  exact Ideal.zero_mem _

variable (p : Ideal R) [p.IsPrime]
    [IsNoetherianRing R] [IsNoetherianRing (rees W)]

/-- The order filtration of the localized ring is separated. -/
theorem loc_separated (hp : W 1 ≤ p) : ⨅ n, loc W p n = ⊥ := by
  let S := Localization.AtPrime p
  let : IsNoetherianRing S := localized_noetherian p
  let φ := algebraMap R S
  let J := p.map φ
  have hj : J ≠ ⊤ := by
    rw [show J = IsLocalRing.maximalIdeal S from IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    exact Ideal.IsPrime.ne_top inferInstance
  obtain ⟨c, hc⟩ := order_to_power W
  refine bot_unique ?_
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing J hj]
  apply le_iInf
  intro n
  refine (iInf_le (loc W p) (n*c)).trans ?_
  change (W (n*c)).map φ ≤ (p.map φ) ^ n
  rw [← Ideal.map_pow]
  exact Ideal.map_mono ((hc n).trans (Ideal.pow_right_mono hp n))

theorem loc_domain (hp : p = W 1) (hmax : p.IsMaximal) [IsDomain (Gr W)] :
    IsDomain (Localization.AtPrime p) := by
  let e := locGrEquiv W p hp hmax
  let : IsDomain (Gr (loc W p)) := Function.Injective.isDomain e.symm e.symm.injective
  exact domain_of_graded (loc W p) (loc_separated W p hp.ge)

variable {K Q : Type} [Field K] [CharP K 2] [CommRing Q] [Algebra K Q]
    [Algebra.FiniteType K Q] (D : Differential K Q) (m : Ideal Q)

/-- The local domain conclusion for the order of cochain representatives. -/
theorem point_domain (q : Ideal D.H) [q.IsPrime] (hq : q = L D m 1)
    (hmax : q.IsMaximal) [IsDomain (Gr (L D m))] :
    IsDomain (Localization.AtPrime (R := D.H) q) := by
  let := D.cohomology_finiteType
  let := Algebra.FiniteType.isNoetherianRing K D.H
  let := class_rees_noetherian D m
  exact loc_domain (L D m) q hq hmax

end
end CharTwo.Local
