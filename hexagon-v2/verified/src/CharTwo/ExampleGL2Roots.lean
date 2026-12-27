import CharTwo.ExampleGL2Tate
import CharTwo.SymbolSLDegree
import CharTwo.SymbolOrbitRanksGeometric
import CharTwo.DegreeTheorem
import CharTwo.SymbolSchemePairs

/-!
# Root datum ranks, t₀ = 1, f = 0, and cor:squares for every flag of GL₂

Over an algebraically closed characteristic-two field `K`, every flag `F` of
`GL₂` has rank `2`, one positive root (`N = 1`), `D = 2`, `r = 1`, `t₀ = 1`,
and `f = 0` (contrasting with `PGL₂` where `t₀ = 0, f = 1`). Every cohomology
class evaluates to a square on `N_{GL₂}`, verifying `cor:squares`: the
stabilizer `C_X` is smooth and `N_{GL₂}` is normal.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
attribute [local instance] finite_type
attribute [local instance] PGL2.finite_type

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem theoremB :
    Nonempty (group K).Flag ∧ ∀ F : (group K).Flag, Nonempty F.Data ∧
      ∀ d : F.Data, d.IndexConventions (reductive K) ∧ d.WeightsAndDegrees (reductive K) ∧
        (group K).extAction_graded.ModuleShift (group K).extInternal d.D d.D :=
  (coordinates K).all_choices (functor_reductive K)

theorem theoremB_scheme :
    (∃ r, Nonempty ((group K).SchemePairs r)) ∧
    ∀ {r : ℕ} (f : (group K).SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : (group K).SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
        f.WeightsAt (reductive K) hf hm hu :=
  theoremBOnSchemePairs K (group K) ((group K).reductive_iff_scheme.mp (reductive K))

omit [CharP K 2] in
theorem exists_sq_field (c : K) : ∃ s : K, s ^ 2 = c := by
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
    decide
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨s, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hs
  exact sub_eq_zero.mp hs

theorem squares_eq_set : (squares K (N K) : Set (N K)) = {b | ∃ a : N K, a ^ 2 = b} := by
  ext b
  constructor
  · intro hb
    change b ∈ Algebra.adjoin K _ at hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap c =>
      obtain ⟨s, hs⟩ := exists_sq_field K c
      exact ⟨algebraMap K (N K) s, by rw [← map_pow, hs]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a + c, AffineGroup.add_sq K a c⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a * c, mul_pow a c 2⟩
  · rintro ⟨a, rfl⟩
    exact sq_mem K a

section AllFlags
variable {K} {F : (group K).Flag} (d : F.Data)

theorem degree_two : ∃ i : d.Λ, d.degree i.val = 2 := by
  let p : PGL2.E K := ⟨_, PGL2.UV K⟩
  let z := (cup K).symm p
  have he : (cup K z).val = PGL2.U K * PGL2.V K :=
    congrArg Subtype.val ((cup K).apply_symm_apply p)
  have hx : z ∈ (group K).Hq 2 := by
    rw [cup_degree, he]
    exact (isHomogeneous_X K _).mul (isHomogeneous_X K _)
  have hn : z ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) he.symm
  exact SL2.dominant_of_degree (reductive K) d hx hn

theorem cascade_nonempty : d.cascade.Nonempty := by
  by_contra hn
  obtain ⟨i, hi⟩ := degree_two d
  rw [d.degree_sum, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hi
  omega

theorem rank : F.rank = 2 ∧ d.N = 1 := by
  have he := (root_structure K (group K) (reductive K) F d).1.dimension
  rw [dimension] at he
  have hpos : 0 < d.N := Finset.card_pos.mpr ((cascade_nonempty d).mono d.recursion.subset)
  have hlt : d.N < 2 := by
    by_contra hge
    have hr0 : F.rank = 0 := by omega
    obtain ⟨a, ha⟩ := (cascade_nonempty d).mono d.recursion.subset
    have hne : a ≠ 0 := ((d.positive a).mp ha).1
    apply hne
    funext i
    exact Fin.elim0 (hr0 ▸ i)
  omega

theorem cascade_all : d.cascade = d.roots := by
  obtain ⟨a, ha⟩ := cascade_nonempty d
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show d.roots.card = 1 from (rank d).2)
  refine Finset.Subset.antisymm d.recursion.subset ?_
  have he := d.recursion.subset ha
  rw [hb, Finset.mem_singleton] at he
  rwa [hb, Finset.singleton_subset_iff, ← he]

theorem D_eq : d.D = 2 := by
  have h1 := (d.weights_and_degrees (reductive K)).ext_dimension
  have h2 := (dimensions K).2
  rw [h2] at h1
  exact_mod_cast h1.symm

theorem r_eq : d.r = 1 := by
  have hD : d.D = d.N + d.r := rfl
  have h2 := D_eq d
  have hN := (rank d).2
  omega

/-- Verification of `cor:squares` for `GL₂`: on any cascade orbit point `X`,
every cohomology class evaluates to a square on `N_{GL₂}`, the scheme
stabilizer `C_X` is smooth, `N_{GL₂}` is normal, and `d.f = 0`. -/
theorem cor_squares (r : d.CascadeParameters) {E : ↥d.cascade → (group K).lie}
    (hE : d.NegativeVectors E) :
    ∃ (hn : r.n ^ 2 = 1) (hx : (group K).rsq (∑ i, E i) = 0)
      (_o : d.OrbitOnExt (reductive K) r.n hn (∑ i, E i) hx),
      d.OrbitRanks (reductive K).smooth r.n hn (∑ i, E i) hx ∧
      (((group K).coneAction (reductive K).smooth).schemeStabilizer
        (coneEval (∑ i, E i) hx)).scheme.Smooth ∧
      IsIntegrallyClosed (N K) ∧
      d.f = 0 := by
  obtain ⟨hn, hx, o, hr, _, hlie⟩ := (d.degrees (reductive K)).both r hE
  have hlocus :
      (↑(AlgebraAction.OrbitRow.middle ((reductive K).extEvaluation.toAlgHom)).range : Set (N K)) =
        {b | ∃ a : N K, a ^ 2 = b} := by
    rw [← squares_eq_set K, ← invariants_eq_squares K]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ((reductive K).extEvaluation x).property
    · intro hy
      obtain ⟨x, hx'⟩ := (reductive K).extEvaluation.surjective ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx'⟩
  obtain ⟨hsmooth, hnorm⟩ := hlie.locus.mp hlocus
  have hf0 : d.f = 0 := hlie.smooth.mp hsmooth
  exact ⟨hn, hx, o, hr, hsmooth, hnorm, hf0⟩

theorem f_eq_zero : d.f = 0 := by
  obtain ⟨r⟩ := (d.degrees (reductive K)).existence
  obtain ⟨_, _, _, _, _, _, hf0⟩ := cor_squares d r (r.negative (reductive K))
  exact hf0

theorem t0_eq_one : d.t₀ = 1 := by
  have h := (d.orbit_lattice_formula (reductive K)).2.2.2.1
  rw [f_eq_zero d, zero_add, r_eq d] at h
  exact h

/-- Orbit-arrow ranks for `GL₂` over every characteristic-two field `L`:
`t₀ = 1, f = 0`, trivial opposition quotient, and both arrows have rank `1`
(contrasting with `SL₂` `(0, 1, 1, 0)` and `PGL₂` `(0, 1, 0, 1)`). -/
theorem orbit_arrow_ranks (L : Type) [Field L] [CharP L 2] :
    d.t₀ = 1 ∧ d.f = 0 ∧ Nat.card (d.Γ ⧸ d.orbitImage) = 1 ∧
      Module.finrank L (LinearMap.range (d.orbitPsi L)) = 1 ∧
      Module.finrank L (LinearMap.range (d.orbitAlpha L)) = 1 := by
  have ht := t0_eq_one d
  have hf := f_eq_zero d
  have hr := r_eq d
  have hcard : Nat.card (d.Γ ⧸ d.orbitImage) = 1 := by
    have h := (d.orbit_lattice_formula (reductive K)).2.1
    rw [hf, pow_zero] at h
    exact h
  have hw := d.orbit_involutive (reductive K)
  have hsum := (d.index_geometry (reductive K)).2.orbit_cascade_rank hw L
  rw [hr, ht] at hsum
  have hc1 : Fintype.card ↥d.cascade = 1 := by
    rw [Fintype.card_coe, cascade_all d]
    exact (rank d).2
  have hpsi_le : Module.finrank L (LinearMap.range (d.orbitPsi L)) ≤ 1 := by
    calc
      Module.finrank L (LinearMap.range (d.orbitPsi L))
          ≤ Module.finrank L (↥d.cascade → L) := LinearMap.finrank_range_le _
      _ = Fintype.card ↥d.cascade := Module.finrank_pi L
      _ = 1 := hc1
  have halpha_le : Module.finrank L (LinearMap.range (d.orbitAlpha L)) ≤ 1 := by
    calc
      Module.finrank L (LinearMap.range (d.orbitAlpha L))
          ≤ Module.finrank L (↥d.cascade → L) := Submodule.finrank_le _
      _ = Fintype.card ↥d.cascade := Module.finrank_pi L
      _ = 1 := hc1
  exact ⟨ht, hf, hcard, by omega, by omega⟩

theorem canonical :
    (group K).cupAction_graded.ModuleShift (group K).cupInternal 2 2 ∧
    (group K).extAction_graded.ModuleShift (group K).extInternal 2 2 := by
  obtain ⟨F'⟩ := CharTwo.flag_existence K (group K) (reductive K)
  obtain ⟨d'⟩ := F'.data_exists (reductive K)
  have h := (gradedConsequences.all_flags K (group K) (reductive K) F' d').2
  rwa [D_eq d'] at h

end AllFlags

theorem scheme_pair_rank (r : ℕ) (p : (group K).SchemePairs r) : r = 2 := by
  obtain ⟨⟨T, U⟩, ht, hu, hi⟩ := (group K).pairEquiv r p
  obtain ⟨V, ⟨hv, he⟩, _⟩ := T.existsUnique_opposite (reductive K) ht hu hi
  let F : (group K).Flag := ⟨r, T, ht, U, V, hu, hv, he⟩
  obtain ⟨d⟩ := F.data_exists (reductive K)
  exact (rank d).1

theorem scheme_pairs_iff (r : ℕ) : Nonempty ((group K).SchemePairs r) ↔ r = 2 := by
  refine ⟨fun ⟨p⟩ => scheme_pair_rank K r p, ?_⟩
  rintro rfl
  obtain ⟨j, ⟨p⟩⟩ := (theoremB_scheme K).1
  exact scheme_pair_rank K j p ▸ Nonempty.intro p

end
end CharTwo.GL2
