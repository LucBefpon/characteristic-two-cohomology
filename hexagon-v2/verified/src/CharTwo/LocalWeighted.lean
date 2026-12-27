import CharTwo.LocalSecond
import CharTwo.LocalGradeEquiv
import CharTwo.LocalTranslate

/-! # Degrees of the normal representatives and their restrictions -/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K]

/-- A substitution by linear forms preserves total degree. -/
theorem map_homogeneous (f : Q I K →ₐ[K] Q J K)
    (h : ∀ i, (f (X i)).IsHomogeneous 1) {n : ℕ} {p : Q I K} (hp : p.IsHomogeneous n) :
    (f p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  have he : Finsupp.degree a = n :=
    Int.natCast_inj.mp (Vertex.hom_nat.mpr hp (mem_support_iff.mp ha))
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod, C_eq_algebraMap, AlgHom.commutes,
    ← C_eq_algebraMap, ← he, Finsupp.degree_apply]
  simpa only [zero_add] using (isHomogeneous_C J (p.coeff a)).mul
    (IsHomogeneous.prod a.support (fun i => f (X i ^ a i)) (fun i => a i)
      (fun i _ => by rw [map_pow]; simpa only [one_mul] using (h i).pow (a i)))

namespace Pairs

theorem embed_monomial (a : I →₀ ℕ) (q : Q J K) :
    embed (monomial a q) = rename z q * ∏ i ∈ a.support, (X (u i) ^ 2) ^ a i := by
  rw [monomial_eq, Finsupp.prod, map_mul, embed_C, map_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ _ => by rw [map_pow, embed_X])

theorem embed_homogeneous (a : I →₀ ℕ) {q : Q J K} {k : ℕ} (hq : q.IsHomogeneous k) :
    (embed (monomial a q)).IsHomogeneous (2 * Finsupp.degree a + k) := by
  rw [embed_monomial, mul_comm, Finsupp.degree_apply, Finset.mul_sum]
  apply IsHomogeneous.mul
  · apply IsHomogeneous.prod
    intro i _
    simpa only [one_mul] using ((isHomogeneous_X K (u (J := J) i)).pow 2).pow (a i)
  · exact map_homogeneous _ (fun j => by rw [rename_X]; exact isHomogeneous_X _ _) hq

theorem restrict_monomial {n : ℕ} {a : Slots I J →₀ ℕ} (ha : Finsupp.degree a = n) (c : K) :
    restrict (monomial a c) = 0 ∨
      ∃ (b : I →₀ ℕ) (e : J →₀ ℕ), Finsupp.degree b + Finsupp.degree e = n ∧
        restrict (monomial a c) = monomial b (monomial e c) := by
  induction n generalizing a with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff a).mp ha]
    right
    refine ⟨0, 0, by simp, ?_⟩
    rw [monomial_zero', monomial_zero', monomial_zero', C_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (Q J K) (Rep I J K)]
    rfl
  | succ n ih =>
    obtain ⟨s, d, rfl, hd⟩ := decompose_degree ha
    have he : monomial (Finsupp.single s 1 + d) c = X s * monomial d c := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [he, map_mul]
    rcases ih hd with h | ⟨b, e, hbe, h⟩
    · exact Or.inl (by rw [h, mul_zero])
    rw [h]
    rcases s with i | j | i
    · right
      refine ⟨Finsupp.single i 1 + b, e, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]; omega
      · rw [restrict_u, X, monomial_mul_monomial, one_mul]
    · right
      refine ⟨b, Finsupp.single j 1 + e, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]; omega
      · rw [restrict_z, C_mul_monomial, X, monomial_mul_monomial, one_mul]
    · exact Or.inl (by rw [restrict_v, zero_mul])

theorem restrict_coeff_degree {n : ℕ} {p : Q (Slots I J) K} (hp : p.IsHomogeneous n)
    (a : I →₀ ℕ) (e : J →₀ ℕ) (h : ((restrict p).coeff a).coeff e ≠ 0) :
    Finsupp.degree a + Finsupp.degree e = n := by
  classical
  by_contra he
  apply h
  rw [p.as_sum, map_sum, coeff_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hg : Finsupp.degree d = n :=
    Int.natCast_inj.mp (Vertex.hom_nat.mpr hp (mem_support_iff.mp hd))
  rcases restrict_monomial hg (p.coeff d) with hz | ⟨b, c, hbc, hz⟩
  · rw [hz]; rfl
  rw [hz, coeff_monomial]
  split
  next hb =>
    subst b
    have hne : c ≠ e := fun hc => he (hc ▸ hbc)
    rw [coeff_monomial, ite_eq_right hne]
  next => rfl

theorem restrict_coeff_homogeneous {n : ℕ} {p : Q (Slots I J) K} (hp : p.IsHomogeneous n)
    (a : I →₀ ℕ) (h : (restrict p).coeff a ≠ 0) :
    ∃ k, Finsupp.degree a + k = n ∧ ((restrict p).coeff a).IsHomogeneous k := by
  obtain ⟨e, he⟩ := support_nonempty.mpr h
  have hdeg := restrict_coeff_degree hp a e (mem_support_iff.mp he)
  refine ⟨Finsupp.degree e, hdeg, Vertex.hom_nat.mp ?_⟩
  intro b hb
  have hd := restrict_coeff_degree hp a b hb
  exact congrArg (Nat.cast : ℕ → ℤ) (Nat.add_left_cancel (hd.trans hdeg.symm))

end Pairs
end
end CharTwo.Local
