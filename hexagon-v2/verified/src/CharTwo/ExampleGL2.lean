import CharTwo.ExampleGL2Cohomology
import CharTwo.ExampleGL2Tate
import CharTwo.ExampleGL2Roots
import CharTwo.ExampleGL2StdFlag

/-!
# Complete `GL₂` manuscript example (`ex:sl2` completion)

Over any characteristic-two field `K`, this umbrella module collects the complete
formalization of `GL₂` (`inputs/source/degrees.tex`, lines 126–171, and
`inputs/source/introduction.tex`, lines 126–132):
* `central_morphisms`: the scheme-theoretic kernels on EVERY commutative `K`-algebra `R`
  (including nonreduced test algebras) of the central isogeny `SL₂ × G_m → GL₂`
  (`μ₂^diag`) and the central quotient `GL₂ → PGL₂` (`G_m(R)`).
* `exampleA`: `GL₂` is noncommutative and reductive; `H_{GL₂} ≃ₐ[K] FirstExt_{GL₂} ≃ₐ[K]
  GrT_{GL₂} ≃ₐ[K] K[u², uv, v²]` (even degrees only) and `T_{GL₂} ≃ₐ[K] K[u², uv, v²]`
  with exact filtration orders; the reduced restricted nullcone `N_{GL₂}` is isomorphic to
  `N_{SL₂}` (`h² = uv`), is a normal domain, and `H_{GL₂} = k[N_{GL₂}]²`
  (`invariants K = squares K (N K)`), contrasting directly with `PGL₂`.
* `exampleA_natural`: compatibility of `T`, `GrT`, `FirstExt`, and `H` along both
  `GL₂ → PGL₂`, `SL₂ → GL₂`, and `SL₂ × G_m → GL₂`.
* `exampleB`: over algebraically closed `K`, `GL₂` satisfies Theorem B on every flag
  with `rank = 2`, `N = 1`, `r = 1`, `D = 2`, `t₀ = 1`, `f = 0`, smooth `C_X` and normal
  `N_{GL₂}` (`cor:squares`), and on the concrete standard diagonal flag `stdFlag K` the
  root datum has `roots = {e₁ - e₂}`, `coroot(e₁ - e₂) = e₁ - e₂`, and
  `w₀(m, n) = (n, m)`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type
attribute [local instance] PGL2.finite_type
attribute [local instance] SL2Gm.finite_type

/-- Both canonical central morphisms of `GL₂` have their exact scheme-theoretic
kernels on every commutative `K`-algebra `R`: `μ₂^diag` for `SL₂ × G_m → GL₂`
and scalar units `G_m(R)` for `GL₂ → PGL₂`. -/
theorem central_morphisms :
    (∀ (R : Type) [CommRing R] [Algebra K R],
      ((isogeny K).point (R := R)).ker = ((diagMuTwo K).point (R := R)).range ∧
      ∀ x : (SL2Gm.group K).Point R,
        (isogeny K).point x = 1 ↔
          ∃ w : rootsOfUnity 2 R, SL2Gm.points K R x = (scalarSL w, w.val)) ∧
    (∀ (R : Type) [CommRing R] [Algebra K R],
      ((toPGL K).point (R := R)).ker = ((centerGm K).point (R := R)).range ∧
      ∀ x : (group K).Point R,
        (toPGL K).point x = 1 ↔
          ∃ z : Rˣ, points K R x = Matrix.GeneralLinearGroup.scalar (Fin 2) z) ∧
    (toPGL K).comp (toSL K) = PGL2.projection K ∧
    (toPGL K).comp (isogeny K) = (PGL2.projection K).comp (prSL K) :=
  ⟨fun _ _ _ => ⟨isogeny_kernel_eq_range K, isogeny_kernel K⟩,
    fun _ _ _ => ⟨toPGL_kernel_eq_range K, toPGL_kernel K⟩,
    toPGL_comp_toSL K, toPGL_comp_isogeny K⟩

/-- Complete Theorem A calculation for `GL₂` over every characteristic-two field `K`,
including `H_{GL₂} = k[N_{GL₂}]²` and normality of `N_{GL₂}`. -/
theorem exampleA :
    (∃ x y : (group K).Point K, x * y ≠ y * x) ∧ (group K).Reductive ∧
    (group K).EvaluationAndSymbols (reductive K).smooth ∧
    (∀ (L : Type) [Field L] [Algebra K L] [CharP L 2], (group K).ScalarComparison L) ∧
    Module.finrank K (group K).lie = 4 ∧
    (∀ n z, z ∈ (group K).F n ↔ (tate K z).val ∈ SL2.O K ^ n) ∧
    (∀ n z, z ∈ Symbol.grade K (group K).F n ↔ (graded K z).val.IsHomogeneous n) ∧
    (∀ n z, z ∈ (group K).FirstExtq n ↔ (cohomology K z).val.IsHomogeneous n) ∧
    (∀ n z, z ∈ (group K).Hq n ↔ (cup K z).val.IsHomogeneous n) ∧
    (∀ n : ℕ, Odd n → (group K).FirstExtq n = ⊥) ∧
    (∀ n : ℕ, Odd n → (group K).Hq n = ⊥) ∧
    invariants K = squares K (N K) ∧
    IsDomain (N K) ∧ IsIntegrallyClosed (N K) :=
  ⟨noncommutative K, reductive K, theoremA K,
    fun L _ _ _ => manuscript.scalar.base_change K (group K) L,
    dimension K, order K, graded_degree K, degree K, cup_degree K,
    fun _ => no_odd K, fun _ => cup_no_odd K,
    invariants_eq_squares K, cone_domain K, cone_normal K⟩

/-- Compatibility of `T`, `GrT`, `FirstExt`, and `H` under `GL₂ → PGL₂`,
`SL₂ → GL₂`, and `SL₂ × G_m → GL₂`. -/
theorem exampleA_natural :
    (reductive K).comparisonActions.Natural (PGL2.reductive K).comparisonActions
      (toPGL K) (maps K) (PGL2.maps K) ∧
    (SL2.reductive K).comparisonActions.Natural (reductive K).comparisonActions
      (toSL K) (SL2.reductive K).maps (maps K) ∧
    (∀ z, cohomology K ((toPGL K).pullExt z) = PGL2.cohomology K z) ∧
    (∀ z, cup K ((toPGL K).pullH z) = PGL2.cup K z) ∧
    (∀ z, graded K ((toPGL K).pullGrT z) = PGL2.graded K z) ∧
    (∀ z, (toSL K).pullT z = SL2.tate K (tate K z).val) ∧
    (∀ z, (toSL K).pullExt z = SL2.cohomology K (cohomology K z).val) ∧
    (∀ z, (toSL K).pullH z = SL2.cup K (cup K z).val) ∧
    (∀ z, (isogeny K).pullT z = (prSL K).pullT (SL2.tate K (tate K z).val)) ∧
    (∀ z, (isogeny K).pullExt z = (prSL K).pullExt (SL2.cohomology K (cohomology K z).val)) ∧
    (∀ z, (isogeny K).pullH z = (prSL K).pullH (SL2.cup K (cup K z).val)) :=
  ⟨natural_toPGL K, natural_toSL K, cohomology_pullExt K, cup_pullH K, graded_pullGrT K,
    toSL_pullT K, toSL_pullExt K, toSL_pullH K,
    isogeny_pullT K, isogeny_pullExt K, isogeny_pullH K⟩

/-- Complete Theorem B and rank/orbit invariant calculation for `GL₂` over an
algebraically closed field `K` of characteristic two, verifying `t₀ = 1`, `f = 0`,
`cor:squares`, and the explicit diagonal flag datum. -/
theorem exampleB [IsAlgClosed K] :
    Nonempty ((group K).SchemePairs 2) ∧ Nonempty (group K).Flag ∧
    (stdData K).roots = {α₀} ∧
    (stdData K).coroot α₀ = α₀ ∧
    (∀ x : Lattice 2, (stdData K).w₀ x = ![coord1 x, coord0 x]) ∧
    (stdData K).t₀ = 1 ∧ (stdData K).f = 0 ∧
    (∀ F : (group K).Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      d.IndexConventions (reductive K) ∧ d.WeightsAndDegrees (reductive K) ∧
      F.rank = 2 ∧ d.N = 1 ∧ d.r = 1 ∧ d.D = 2 ∧ d.cascade = d.roots ∧
      d.t₀ = 1 ∧ d.f = 0 ∧
      (∀ (L : Type) [Field L] [CharP L 2],
        Nat.card (d.Γ ⧸ d.orbitImage) = 1 ∧
        Module.finrank L (LinearMap.range (d.orbitPsi L)) = 1 ∧
        Module.finrank L (LinearMap.range (d.orbitAlpha L)) = 1) ∧
      (∀ (r : d.CascadeParameters) {E : ↥d.cascade → (group K).lie} (_hE : d.NegativeVectors E),
        ∃ (_hn : r.n ^ 2 = 1) (hx : (group K).rsq (∑ i, E i) = 0),
          (((group K).coneAction (reductive K).smooth).schemeStabilizer
            (coneEval (∑ i, E i) hx)).scheme.Smooth ∧
          IsIntegrallyClosed (N K) ∧ d.f = 0)) ∧
    (group K).cupAction_graded.ModuleShift (group K).cupInternal 2 2 ∧
    (group K).extAction_graded.ModuleShift (group K).extInternal 2 2 := by
  obtain ⟨hf, h⟩ := theoremB K
  refine ⟨(scheme_pairs_iff K 2).mpr rfl, hf, stdData_roots K, stdData_coroot K, stdData_w0 K,
    (stdData_orbit_invariants K).1, (stdData_orbit_invariants K).2, fun F => ⟨(h F).1, fun d => ?_⟩,
    (canonical (K := K)).1, (canonical (K := K)).2⟩
  obtain ⟨hi, hw, _⟩ := (h F).2 d
  refine ⟨hi, hw, (rank d).1, (rank d).2, r_eq d, D_eq d, cascade_all d,
    t0_eq_one d, f_eq_zero d, fun L _ _ => ?_, fun r _ hE => ?_⟩
  · obtain ⟨_, _, hcard, hpsi, halpha⟩ := orbit_arrow_ranks d L
    exact ⟨hcard, hpsi, halpha⟩
  · obtain ⟨hn, hx, _, _, hsmooth, hnorm, hf0⟩ := cor_squares d r hE
    exact ⟨hn, hx, hsmooth, hnorm, hf0⟩

end
end CharTwo.GL2
