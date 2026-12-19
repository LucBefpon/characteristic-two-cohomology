import CharTwo.ExampleCoupledPGL2Cohomology

/-!
# Inversion Tate algebra and first-kernel cohomology of `G = (SL₂ × SL₂) / μ₂^diag`

We identify `T_G`, `GrT_G`, `FirstExt_G`, and `H_G` with the even-total-degree
subalgebra `Even4 K ⊆ K[u₁, v₁, u₂, v₂]`, prove odd-degree vanishing and
`dim_K (H_G)_2 = 10`, establish naturality along `SL₂ × SL₂ → G → PGL₂ × PGL₂`,
and exhibit the mixed degree-2 class `u₁ * u₂ ∈ (H_G)_2` missing from the
image of `H_{PGL₂ × PGL₂}`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup MvPolynomial Symbol Local

variable (K : Type) [Field K] [CharP K 2]

theorem odd_sigma (z : A2 K) : odd K ((S2 K).σ z) = (S2 K).σ (odd K z) := by
  induction z using gen_induction K with
  | scalar r =>
    have h1 : (S2 K).σ (Algebra.ofId K (A2 K) r) = Algebra.ofId K (A2 K) r :=
      (S2 K).σ.commutes r
    rw [h1, odd_scalar, map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | mul u g hu =>
    rw [map_mul, sigma_gen, odd_mul, odd_mul, odd_gen, odd_gen, hu, map_add, map_mul, map_mul,
      sigma_gen]

theorem project_sigma (z : A2 K) : project K ((S2 K).σ z) = (group K).σ (project K z) :=
  Coord.ext K (by
    change (S2 K).σ z - odd K ((S2 K).σ z) = (S2 K).σ (z - odd K z)
    rw [odd_sigma, map_sub])

abbrev FixedG := Frontier.Tate.fixedRing (group K).σ.toRingHom
abbrev FixedS2 := Frontier.Tate.fixedRing (S2 K).σ.toRingHom

def pushFixed (z : FixedG K) : FixedS2 K :=
  ⟨incl K z.val, ((projection K).inv _).symm.trans (congrArg (incl K) z.prop)⟩

def projectFixed (z : FixedS2 K) : FixedG K :=
  ⟨project K z.val, (project_sigma K _).symm.trans (congrArg (project K) z.prop)⟩

theorem pullT_fixed (z : FixedG K) :
    (projection K).pullT (cls (group K).σ.toRingHom z) =
      cls (S2 K).σ.toRingHom (pushFixed K z) :=
  mapTate_cls (projection K).pull.toRingHom (projection K).inv z

theorem push_project (z : FixedG K) : projectFixed K (pushFixed K z) = z :=
  Subtype.ext (project_incl K z.val)

theorem project_eq {z w : FixedS2 K}
    (he : cls (S2 K).σ.toRingHom z = cls (S2 K).σ.toRingHom w) :
    cls (group K).σ.toRingHom (projectFixed K z) =
      cls (group K).σ.toRingHom (projectFixed K w) := by
  obtain ⟨r, hr⟩ := (cls_eq_iff z w).mp he
  apply (cls_eq_iff _ _).mpr
  refine ⟨project K r, ?_⟩
  change project K r + (group K).σ (project K r) = project K z.val - project K w.val
  rw [← project_sigma, ← map_add, ← map_sub]
  exact congrArg (project K) hr

theorem pullT_injective : Function.Injective (projection K).pullT := by
  intro z w he
  obtain ⟨a, rfl⟩ := cls_surjective _ z
  obtain ⟨b, rfl⟩ := cls_surjective _ w
  rw [pullT_fixed, pullT_fixed] at he
  have h := project_eq K he
  rwa [push_project, push_project] at h

/-- Off-diagonal generator indices corresponding to `u₁, v₁, u₂, v₂`. -/
def offIdx : Fin 4 → GenIdx :=
  ![(0, (0, 1)), (0, (1, 0)), (1, (0, 1)), (1, (1, 0))]

omit [CharP K 2] in
theorem bcS2_X (i : Fin 4) : bcS2 K (X i) = gen K (offIdx i) := by
  fin_cases i <;> simp [bcS2, offIdx, b1, c1, b2, c2]

omit [CharP K 2] in
theorem bcS2_even (p : P4 K) (hp : p ∈ Even4 K) : bcS2 K p ∈ even K := by
  have hle : Even4 K ≤ (even K).comap (bcS2 K) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change bcS2 K ((X i : P4 K) * X j) ∈ even K
    rw [map_mul, bcS2_X, bcS2_X]
    exact q_mem K (offIdx i) (offIdx j)
  exact hle hp

private theorem decompose_deg4 {m : Fin 4 →₀ ℕ} {n : ℕ}
    (hm : Finsupp.degree m = n + 1) :
    ∃ (i : Fin 4) (m' : Fin 4 →₀ ℕ), m = Finsupp.single i 1 + m' ∧ Finsupp.degree m' = n := by
  have hne : m ≠ 0 := fun h => by rw [h, map_zero] at hm; omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let m' := m - Finsupp.single i 1
  have hadd : Finsupp.single i 1 + m' = m := by
    ext j
    dsimp only [m']
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]
  refine ⟨i, m', hadd.symm, ?_⟩
  have hd := congrArg Finsupp.degree hadd
  rw [map_add, Finsupp.degree_single, hm] at hd
  omega

theorem bcS2_project (p : P4 K) :
    ∃ q : P4 K, q ∈ Even4 K ∧ incl K (project K (bcS2 K p)) = bcS2 K q := by
  rw [p.as_sum, map_sum, map_sum, map_sum]
  have hterm (m : Fin 4 →₀ ℕ) (c : K) :
      ∃ q : P4 K, q ∈ Even4 K ∧
        incl K (project K (bcS2 K (monomial m c))) = bcS2 K q := by
    by_cases he : Even (Finsupp.degree m)
    · have hm : monomial m c ∈ Even4 K := by
        rw [mem_Even4_iff]
        intro m' hm'
        rw [mem_support_iff, coeff_monomial] at hm'
        have hEq : m = m' := by by_contra h; exact hm' (ite_eq_right h)
        exact hEq ▸ he
      refine ⟨monomial m c, hm, ?_⟩
      exact congrArg (incl K) (project_incl K ⟨bcS2 K (monomial m c), bcS2_even K _ hm⟩)
    · have hodd : Odd (Finsupp.degree m) := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨i, m', rfl, hm'⟩ := decompose_deg4 (n := 2 * k) hk
      have hmev : monomial m' c ∈ Even4 K := by
        rw [mem_Even4_iff]
        intro m'' hm''
        rw [mem_support_iff, coeff_monomial] at hm''
        have hEq : m' = m'' := by by_contra h; exact hm'' (ite_eq_right h)
        rw [← hEq, hm']; exact ⟨k, two_mul k⟩
      have hmul : monomial (Finsupp.single i 1 + m') c = monomial m' c * X i := by
        rw [X, monomial_mul_monomial, mul_one, add_comm]
      refine ⟨0, (Even4 K).zero_mem, ?_⟩
      rw [hmul, map_mul, bcS2_X, map_zero]
      change bcS2 K (monomial m' c) * gen K (offIdx i) -
        odd K (bcS2 K (monomial m' c) * gen K (offIdx i)) = 0
      rw [odd_mul, odd_gen, (mem_even K _).mp (bcS2_even K _ hmev)]
      ring
  choose q hq heq using fun m => hterm m (p.coeff m)
  refine ⟨∑ m ∈ p.support, q m, (Even4 K).sum_mem fun m _ => hq m, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => heq m

def fixedPolyG (p : Even4 K) : FixedG K :=
  ⟨⟨bcS2 K p.val, bcS2_even K p.val p.prop⟩, Coord.ext K (sigma_bcS2 K p.val)⟩

theorem pullT_polynomial (p : Even4 K) :
    (projection K).pullT (cls (group K).σ.toRingHom (fixedPolyG K p)) = tateS2 K p.val :=
  (pullT_fixed K _).trans (tateS2_apply K p.val).symm

theorem pullT_range (p : P4 K) :
    tateS2 K p ∈ (projection K).pullT.range ↔ p ∈ Even4 K := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := cls_surjective _ z
    change (projection K).pullT (cls (group K).σ.toRingHom a) = tateS2 K p at hz
    rw [pullT_fixed, tateS2_apply] at hz
    have he := project_eq K hz
    rw [push_project] at he
    obtain ⟨q, hq, hf⟩ := bcS2_project K p
    have he' : projectFixed K (fixedPolyS2 K p) = fixedPolyG K ⟨q, hq⟩ :=
      Subtype.ext (Coord.ext K hf)
    rw [he'] at he
    have e : tateS2 K p = tateS2 K q := by
      rw [tateS2_apply, ← hz, ← pullT_fixed, he]
      exact pullT_polynomial K ⟨q, hq⟩
    rwa [(tateS2 K).injective e]
  · intro h
    exact ⟨_, pullT_polynomial K ⟨p, h⟩⟩

def tateRead : (group K).T →ₐ[K] P4 K :=
  (tateS2 K).symm.toAlgHom.comp (projection K).pullT

theorem tateRead_mem (z : (group K).T) : tateRead K z ∈ Even4 K := by
  apply (pullT_range K _).mp
  exact ⟨z, ((tateS2 K).apply_symm_apply _).symm⟩

/-- Inversion Tate algebra of `G = (SL₂ × SL₂) / μ₂^diag` as `Even4 K`. -/
def tate : (group K).T ≃ₐ[K] Even4 K :=
  AlgEquiv.ofBijective ((tateRead K).codRestrict _ (tateRead_mem K)) ⟨
    fun _ _ h => pullT_injective K ((tateS2 K).symm.injective (congrArg Subtype.val h)),
    fun p => ⟨cls (group K).σ.toRingHom (fixedPolyG K p), Subtype.ext (by
      change (tateS2 K).symm ((projection K).pullT _) = p.val
      rw [pullT_polynomial, AlgEquiv.symm_apply_apply])⟩⟩

theorem pullT (z : (group K).T) :
    (projection K).pullT z = tateS2 K (tate K z).val :=
  ((tateS2 K).apply_symm_apply _).symm

theorem tate_polynomial (p : Even4 K) :
    (tate K).symm p = cls (group K).σ.toRingHom (fixedPolyG K p) := by
  apply pullT_injective K
  rw [pullT_polynomial, pullT, AlgEquiv.apply_symm_apply]

omit [CharP K 2] in
private theorem counit_offIdx (i : Fin 4) : (S2 K).ε (gen K (offIdx i)) = 0 := by
  rw [← bcS2_X]
  exact ((S2 K).mem_m _).mp (bcS2_origin K (X i) (X_origin i))

private theorem q_offIdx_mem_m (g : GenIdx) (i : Fin 4) :
    q K g (offIdx i) ∈ (group K).m := by
  rw [(group K).mem_m, counit_q, counit_offIdx, mul_zero]

private theorem off_pair_mem_m_sq (i j : Fin 4) :
    q K (offIdx i) (offIdx j) ∈ (group K).m ^ 2 := by
  let ia1 : GenIdx := (0, (0, 0))
  let ib1 : GenIdx := (0, (0, 1))
  let ic1 : GenIdx := (0, (1, 0))
  let ie1 : GenIdx := (0, (1, 1))
  have heq : q K (offIdx i) (offIdx j) =
      q K ia1 (offIdx i) * q K ie1 (offIdx j) -
      q K ib1 (offIdx i) * q K ic1 (offIdx j) := by
    apply incl_injective K
    rw [map_sub, map_mul, map_mul, incl_q, incl_q, incl_q, incl_q, incl_q]
    have hdet := det1 K
    have hcalc : gen K ia1 * gen K (offIdx i) * (gen K ie1 * gen K (offIdx j)) -
        gen K ib1 * gen K (offIdx i) * (gen K ic1 * gen K (offIdx j)) =
        (a1 K * e1 K - b1 K * c1 K) * (gen K (offIdx i) * gen K (offIdx j)) := by
      change (a1 K * gen K (offIdx i)) * (e1 K * gen K (offIdx j)) -
          (b1 K * gen K (offIdx i)) * (c1 K * gen K (offIdx j)) = _
      ring
    rw [hcalc, hdet]
    ring
  rw [heq, pow_two]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_mul (q_offIdx_mem_m K ia1 i) (q_offIdx_mem_m K ie1 j))
    (Ideal.mul_mem_mul (q_offIdx_mem_m K ib1 i) (q_offIdx_mem_m K ic1 j))

private theorem bcG_monomial_mem_pow {m : Fin 4 →₀ ℕ} {k : ℕ} (hk : Finsupp.degree m = 2 * k)
    (c : K) (hm : monomial m c ∈ Even4 K) :
    (⟨bcS2 K (monomial m c), bcS2_even K _ hm⟩ : Coord K) ∈ (group K).m ^ (2 * k) := by
  induction k generalizing m c with
  | zero =>
    rw [mul_zero, pow_zero, Ideal.one_eq_top]
    exact True.intro
  | succ k ih =>
    have h1 : Finsupp.degree m = (2 * k + 1) + 1 := by omega
    obtain ⟨i, m₁, rfl, hm₁⟩ := decompose_deg4 h1
    obtain ⟨j, m₂, rfl, hm₂⟩ := decompose_deg4 hm₁
    have hm₂_ev : monomial m₂ c ∈ Even4 K := by
      rw [mem_Even4_iff]
      intro m' hm'
      rw [mem_support_iff, coeff_monomial] at hm'
      have hEq : m₂ = m' := by by_contra h; exact hm' (ite_eq_right h)
      rw [← hEq, hm₂]; exact ⟨k, two_mul k⟩
    have hmul : monomial (Finsupp.single i 1 + (Finsupp.single j 1 + m₂)) c =
        monomial m₂ c * ((X i : P4 K) * X j) := by
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      congr 1; rw [add_comm m₂, add_assoc]
    have hcoord : (⟨bcS2 K (monomial (Finsupp.single i 1 + (Finsupp.single j 1 + m₂)) c),
        bcS2_even K _ hm⟩ : Coord K) =
        ⟨bcS2 K (monomial m₂ c), bcS2_even K _ hm₂_ev⟩ * q K (offIdx i) (offIdx j) := by
      apply incl_injective K
      rw [map_mul, incl_q]
      change bcS2 K _ = bcS2 K (monomial m₂ c) * (gen K (offIdx i) * gen K (offIdx j))
      rw [hmul, map_mul, map_mul, bcS2_X, bcS2_X]
    rw [hcoord, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    exact Ideal.mul_mem_mul (ih hm₂ c hm₂_ev) (off_pair_mem_m_sq K i j)

private theorem bcG_order {n : ℕ} (p : Even4 K) (hp : p.val ∈ O4 K ^ n) :
    (fixedPolyG K p).val ∈ (group K).m ^ n := by
  have hmon (m : Fin 4 →₀ ℕ) (hm : m ∈ p.val.support) :
      monomial m (p.val.coeff m) ∈ Even4 K := by
    rw [mem_Even4_iff]
    intro m' hm'
    rw [mem_support_iff, coeff_monomial] at hm'
    have hEq : m = m' := by by_contra h; exact hm' (ite_eq_right h)
    exact hEq ▸ (mem_Even4_iff K _).mp p.prop m hm
  have hsum : (fixedPolyG K p).val =
      ∑ m ∈ p.val.support.attach,
        (⟨bcS2 K (monomial m.val (p.val.coeff m.val)), bcS2_even K _ (hmon m.val m.prop)⟩ : Coord K) := by
    apply incl_injective K
    rw [map_sum]
    change bcS2 K p.val = ∑ m ∈ p.val.support.attach, bcS2 K (monomial m.val (p.val.coeff m.val))
    rw [← map_sum, Finset.sum_attach p.val.support (fun m => monomial m (p.val.coeff m)),
      ← p.val.as_sum]
  rw [hsum]
  refine Ideal.sum_mem _ fun m _ => ?_
  have hdeg : n ≤ Finsupp.degree m.val := mem_origin_pow.mp hp m.val m.prop
  obtain ⟨k, hk⟩ := (mem_Even4_iff K _).mp p.prop m.val m.prop
  rw [← two_mul] at hk
  exact Ideal.pow_le_pow_right (hk ▸ hdeg)
    (bcG_monomial_mem_pow K hk (p.val.coeff m.val) (hmon m.val m.prop))

theorem order (n : ℕ) (z : (group K).T) :
    z ∈ (group K).F n ↔ (tate K z).val ∈ O4 K ^ n := by
  constructor
  · intro hz
    have h := (projection K).pullT_mem hz
    rw [pullT] at h
    exact (tateS2_order K n _).mp h
  · intro hp
    rw [← (tate K).symm_apply_apply z, tate_polynomial]
    exact ⟨fixedPolyG K (tate K z), bcG_order K (tate K z) hp, rfl⟩

theorem pullT_strict (n : ℕ) (z : (group K).T) :
    (projection K).pullT z ∈ (S2 K).F n ↔ z ∈ (group K).F n := by
  rw [pullT, tateS2_order, ← order]

/-- Associated graded Tate algebra of `G` as `Even4 K`. -/
def graded : (group K).GrT ≃ₐ[K] Even4 K :=
  subalgebraGraded (group K) (Even4 K) (homogeneousComponent_mem_Even4 K) (tate K) (order K)

theorem graded_degree (n : ℕ) (z : (group K).GrT) :
    z ∈ grade K (group K).F n ↔ (graded K z).val.IsHomogeneous n :=
  subalgebraGraded_degree (group K) (Even4 K) (homogeneousComponent_mem_Even4 K)
    (tate K) (order K) n z

theorem pullGrT (z : (group K).GrT) :
    (projection K).pullGrT z = gradedS2 K (graded K z).val :=
  subalgebraGraded_pullGrT (group K) (Even4 K) (homogeneousComponent_mem_Even4 K)
    (tate K) (order K) (projection K) (pullT K) z

theorem pullGrT_injective : Function.Injective (projection K).pullGrT := by
  intro z w he
  rw [pullGrT, pullGrT] at he
  exact (graded K).injective (Subtype.ext ((gradedS2 K).injective he))

attribute [local instance] finite_type finite_type_S2 finite_type_Adj

/-- First-kernel self-Ext algebra of `G = (SL₂ × SL₂) / μ₂^diag` as `Even4 K`. -/
def cohomology : (group K).FirstExt ≃ₐ[K] Even4 K :=
  (reductive K).maps.symbol.symm.trans (graded K)

theorem cohomology_degree (n : ℕ) (z : (group K).FirstExt) :
    z ∈ (group K).FirstExtq n ↔ (cohomology K z).val.IsHomogeneous n :=
  (symbol_symm_degree K (reductive K) n z).trans (graded_degree K n _)

theorem pullExt (z : (group K).FirstExt) :
    (projection K).pullExt z = cohomologyS2 K (cohomology K z).val :=
  (pullExt_via_symbol K (reductiveS2 K) (reductive K) (projection K) z).trans
    (congrArg (reductiveS2 K).maps.symbol (pullGrT K _))

theorem pullExt_injective : Function.Injective (projection K).pullExt :=
  fun z w he => (cohomology K).injective (Subtype.ext ((cohomologyS2 K).injective
    ((pullExt K z).symm.trans (he.trans (pullExt K w)))))

theorem pullExt_polynomial (p : Even4 K) :
    (projection K).pullExt ((cohomology K).symm p) = cohomologyS2 K p.val :=
  (pullExt K ((cohomology K).symm p)).trans
    (congrArg (cohomologyS2 K) (congrArg Subtype.val ((cohomology K).apply_symm_apply p)))

theorem pullExt_range (p : P4 K) :
    cohomologyS2 K p ∈ (projection K).pullExt.range ↔ p ∈ Even4 K := by
  constructor
  · rintro ⟨z, hz⟩
    exact (cohomologyS2 K).injective ((pullExt K z).symm.trans hz) ▸ (cohomology K z).prop
  · intro h
    exact ⟨_, pullExt_polynomial K ⟨p, h⟩⟩

/-- Normalized bar cup cohomology of `G = (SL₂ × SL₂) / μ₂^diag` as `Even4 K`. -/
def cup : (group K).H ≃ₐ[K] Even4 K :=
  (group K).barExt.trans (cohomology K)

theorem cup_degree (n : ℕ) (z : (group K).H) :
    z ∈ (group K).Hq n ↔ (cup K z).val.IsHomogeneous n :=
  ((group K).barExt_mem_iff n z).symm.trans (cohomology_degree K n _)

theorem pullH (z : (group K).H) :
    (projection K).pullH z = cupS2 K (cup K z).val :=
  pullH_via_barExt K (projection K) z _ (pullExt K ((group K).barExt z))

theorem pullH_injective : Function.Injective (projection K).pullH := by
  intro z w he
  rw [pullH, pullH] at he
  exact (cup K).injective (Subtype.ext ((cupS2 K).injective he))

theorem pullH_range (p : P4 K) :
    cupS2 K p ∈ (projection K).pullH.range ↔ p ∈ Even4 K := by
  constructor
  · rintro ⟨z, hz⟩
    change (projection K).pullH z = cupS2 K p at hz
    rw [pullH] at hz
    exact (cupS2 K).injective hz ▸ (cup K z).prop
  · intro h
    refine ⟨(cup K).symm ⟨p, h⟩, ?_⟩
    change (projection K).pullH ((cup K).symm ⟨p, h⟩) = cupS2 K p
    rw [pullH, AlgEquiv.apply_symm_apply]

/-- Odd-degree first-kernel cohomology of `G` vanishes. -/
theorem no_odd {n : ℕ} (hn : Odd n) : (group K).FirstExtq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  apply (Submodule.mem_bot K).mpr
  apply (cohomology K).injective
  rw [map_zero]
  exact Subtype.ext (odd_zero_Even4 K hn ((cohomology_degree K n z).mp hz) (cohomology K z).prop)

theorem cup_no_odd {n : ℕ} (hn : Odd n) : (group K).Hq n = ⊥ :=
  cup_no_odd_of_ext K (no_odd K hn)

/-- `dim_K (FirstExt_G)_2 = 10` (all 10 quadratic monomials in 4 variables). -/
theorem finrank_FirstExtq_two : Module.finrank K ((group K).FirstExtq 2) = 10 := by
  let e : (group K).FirstExtq 2 ≃ₗ[K] Even4Deg2 K :=
    { toFun := fun x => ⟨cohomology K x.val, (cohomology_degree K 2 x.val).mp x.prop⟩
      invFun := fun p => ⟨(cohomology K).symm p.val,
        (cohomology_degree K 2 _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact p.prop)⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cohomology K) _ _)
      map_smul' := fun r x => Subtype.ext (map_smul (cohomology K) r x.val)
      left_inv := fun x => Subtype.ext ((cohomology K).symm_apply_apply x.val)
      right_inv := fun p => Subtype.ext ((cohomology K).apply_symm_apply p.val) }
  exact e.finrank_eq.trans (finrank_Even4Deg2 K)

/-- `dim_K (H_G)_2 = 10`. -/
theorem finrank_Hq_two : Module.finrank K ((group K).Hq 2) = 10 := by
  let e : (group K).Hq 2 ≃ₗ[K] Even4Deg2 K :=
    { toFun := fun x => ⟨cup K x.val, (cup_degree K 2 x.val).mp x.prop⟩
      invFun := fun p => ⟨(cup K).symm p.val,
        (cup_degree K 2 _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact p.prop)⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cup K) _ _)
      map_smul' := fun r x => Subtype.ext (map_smul (cup K) r x.val)
      left_inv := fun x => Subtype.ext ((cup K).symm_apply_apply x.val)
      right_inv := fun p => Subtype.ext ((cup K).apply_symm_apply p.val) }
  exact e.finrank_eq.trans (finrank_Even4Deg2 K)

section ComparisonToAdj

theorem toAdj_pullT (z : (Adj K).T) :
    (tate K ((toAdj K).pullT z)).val = (tateAdj K z).val := by
  apply (tateS2 K).injective
  have h1 := pullT K ((toAdj K).pullT z)
  have hc := DFunLike.congr_fun (Hom.pullT_comp (toAdj K) (projection K)) z
  rw [toAdj_comp_projection, AlgHom.comp_apply] at hc
  exact h1.symm.trans (hc.symm.trans (adjProj_pullT K z))

theorem toAdj_pullGrT (z : (Adj K).GrT) :
    (graded K ((toAdj K).pullGrT z)).val = (gradedAdj K z).val := by
  apply (gradedS2 K).injective
  have h1 := pullGrT K ((toAdj K).pullGrT z)
  have hc := DFunLike.congr_fun ((projection K).pullGrT_comp (toAdj K)) z
  rw [toAdj_comp_projection, AlgHom.comp_apply] at hc
  exact h1.symm.trans (hc.symm.trans (adjProj_pullGrT K z))

private theorem pullExt_comp_apply {A B C : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    (g : H.Hom L) (f : G.Hom H) (z : L.FirstExt) :
    f.pullExt (g.pullExt z) = (g.comp f).pullExt z :=
  (DFunLike.congr_fun (Hom.pullExt_comp g f) z).symm

private theorem pullH_comp_apply {A B C : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    (g : H.Hom L) (f : G.Hom H) (z : L.H) :
    f.pullH (g.pullH z) = (g.comp f).pullH z :=
  (DFunLike.congr_fun (Hom.pullH_comp g f) z).symm

theorem toAdj_pullExt (z : (Adj K).FirstExt) :
    (cohomology K ((toAdj K).pullExt z)).val = (cohomologyAdj K z).val := by
  apply (cohomologyS2 K).injective
  have h1 := pullExt K ((toAdj K).pullExt z)
  have h2 := pullExt_comp_apply K (toAdj K) (projection K) z
  have h3 : ((toAdj K).comp (projection K)).pullExt z = (adjProj K).pullExt z :=
    congrArg (fun φ : (S2 K).Hom (Adj K) => φ.pullExt z) (toAdj_comp_projection K)
  exact h1.symm.trans (h2.trans (h3.trans (adjProj_pullExt K z)))

theorem toAdj_pullH (z : (Adj K).H) :
    (cup K ((toAdj K).pullH z)).val = (cupAdj K z).val := by
  apply (cupS2 K).injective
  have h1 := pullH K ((toAdj K).pullH z)
  have h2 := pullH_comp_apply K (toAdj K) (projection K) z
  have h3 : ((toAdj K).comp (projection K)).pullH z = (adjProj K).pullH z :=
    congrArg (fun φ : (S2 K).Hom (Adj K) => φ.pullH z) (toAdj_comp_projection K)
  exact h1.symm.trans (h2.trans (h3.trans (adjProj_pullH K z)))

theorem toAdj_pullExt_injective : Function.Injective (toAdj K).pullExt :=
  fun x y h => (cohomologyAdj K).injective (Subtype.ext
    ((toAdj_pullExt K x).symm.trans
      ((congrArg (fun u => (cohomology K u).val) h).trans (toAdj_pullExt K y))))

theorem toAdj_pullH_injective : Function.Injective (toAdj K).pullH :=
  fun x y h => (cupAdj K).injective (Subtype.ext
    ((toAdj_pullH K x).symm.trans
      ((congrArg (fun u => (cup K u).val) h).trans (toAdj_pullH K y))))

theorem toAdj_pullExt_range (z : (group K).FirstExt) :
    z ∈ (toAdj K).pullExt.range ↔ (cohomology K z).val ∈ Adj4 K := by
  constructor
  · rintro ⟨w, rfl⟩
    change (cohomology K ((toAdj K).pullExt w)).val ∈ Adj4 K
    rw [toAdj_pullExt]
    exact (cohomologyAdj K w).prop
  · intro hz
    refine ⟨(cohomologyAdj K).symm ⟨(cohomology K z).val, hz⟩, ?_⟩
    apply (cohomology K).injective
    apply Subtype.ext
    change (cohomology K ((toAdj K).pullExt _)).val = (cohomology K z).val
    rw [toAdj_pullExt, AlgEquiv.apply_symm_apply]

theorem toAdj_pullH_range (z : (group K).H) :
    z ∈ (toAdj K).pullH.range ↔ (cup K z).val ∈ Adj4 K := by
  constructor
  · rintro ⟨w, rfl⟩
    change (cup K ((toAdj K).pullH w)).val ∈ Adj4 K
    rw [toAdj_pullH]
    exact (cupAdj K w).prop
  · intro hz
    refine ⟨(cupAdj K).symm ⟨(cup K z).val, hz⟩, ?_⟩
    apply (cup K).injective
    apply Subtype.ext
    change (cup K ((toAdj K).pullH _)).val = (cup K z).val
    rw [toAdj_pullH, AlgEquiv.apply_symm_apply]

/-- The mixed degree-2 element `u₁ * u₂ ∈ (FirstExt_G)_2`. -/
def mixedExt : (group K).FirstExt :=
  (cohomology K).symm ⟨u1 K * u2 K, u1_u2_mem_Even4 K⟩

/-- The mixed degree-2 element `u₁ * u₂ ∈ (H_G)_2`. -/
def mixedH : (group K).H :=
  (cup K).symm ⟨u1 K * u2 K, u1_u2_mem_Even4 K⟩

theorem mixedExt_barExt : (group K).barExt (mixedH K) = mixedExt K := by
  apply (cohomology K).injective
  change cup K (mixedH K) = cohomology K (mixedExt K)
  rw [mixedH, mixedExt, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem mixedExt_pull :
    (projection K).pullExt (mixedExt K) = cohomologyS2 K (u1 K * u2 K) :=
  pullExt_polynomial K ⟨u1 K * u2 K, u1_u2_mem_Even4 K⟩

theorem mixedExt_ne_zero : mixedExt K ≠ 0 := by
  intro h
  have h1 := congrArg (fun z => (cohomology K z).val) h
  rw [mixedExt, AlgEquiv.apply_symm_apply, map_zero, Subalgebra.coe_zero] at h1
  exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 2) h1

theorem mixedH_ne_zero : mixedH K ≠ 0 := by
  intro h
  exact mixedExt_ne_zero K (by rw [← mixedExt_barExt, h, map_zero])

theorem mixedExt_deg_two : mixedExt K ∈ (group K).FirstExtq 2 := by
  rw [cohomology_degree, mixedExt, AlgEquiv.apply_symm_apply]
  exact (isHomogeneous_X K 0).mul (isHomogeneous_X K 2)

theorem mixedH_deg_two : mixedH K ∈ (group K).Hq 2 := by
  rw [cup_degree, mixedH, AlgEquiv.apply_symm_apply]
  exact (isHomogeneous_X K 0).mul (isHomogeneous_X K 2)

theorem mixedExt_not_mem_toAdj_range : mixedExt K ∉ (toAdj K).pullExt.range := by
  rw [toAdj_pullExt_range, mixedExt, AlgEquiv.apply_symm_apply]
  exact u1_u2_not_mem_Adj4 K

theorem mixedH_not_mem_toAdj_range : mixedH K ∉ (toAdj K).pullH.range := by
  rw [toAdj_pullH_range, mixedH, AlgEquiv.apply_symm_apply]
  exact u1_u2_not_mem_Adj4 K

theorem toAdj_pullExt_range_lt : (toAdj K).pullExt.range < ⊤ :=
  lt_top_iff_ne_top.mpr fun h => mixedExt_not_mem_toAdj_range K (h ▸ True.intro)

theorem toAdj_pullH_range_lt : (toAdj K).pullH.range < ⊤ :=
  lt_top_iff_ne_top.mpr fun h => mixedH_not_mem_toAdj_range K (h ▸ True.intro)

end ComparisonToAdj

end
end CharTwo.Coupled
