import Rev59.ReleaseBase
import Extension.All
import ExtensionA204.SplittingUpgrades
import ExtensionA204.OrbitAndOrdinary
import ExtensionA204.FaceAndDoubleRees
import ExtensionA204.IntegrationDischarge
import ExtensionA204.ChowObstruction
import Extension2C.All

/-!
# Revision-specific statement map — PUBLIC `v1.0.1` RELEASE ONLY (Base + Extensions)

This file imports **exclusively** verified modules from the public tag
`characteristic-two-cohomology` `v1.0.1` (`fe7417b63474fbeb801fcc67e7f492a2a83713c7`,
Lean 4.36.0): `Rev59.ReleaseBase` (`CharTwo`) plus `Extension`, `ExtensionA204`, and
`Extension2C`. Zero private `AstraSprint` or overlay modules are imported.

Every conditional theorem explicitly exposes all additional mathematical assumptions as
parameters in its type.
-/
namespace Rev59.Release
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CharTwo CharTwo.AffineGroup

/-! ## Main Theorem A extensions (`thm:main`, `cor:field`, `thm:relative`) — `v1.0.1` -/

section ExtTheoremA

open CharTwo.Extension.IntrinsicOrder CharTwo.Extension.ConstantRees
  CharTwo.Extension.Rigidity CharTwo.Extension.Splitting
  CharTwo.ExtensionA204.SplittingUpgrades

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A}

/-- **Theorem A core + intrinsic order on `k[I]` over an ARBITRARY field of characteristic 2**
(`v1.0.1` direct: `Rev59.Release.theoremA_base_arbitrary_field` + `Extension.IntrinsicOrder`). -/
theorem theoremA_core_arbitrary_field (h : G.Reductive) :
    EvaluationBase G h.smooth ∧
    (∀ (q : ℕ) (x : G.T), x ∈ G.F q ↔ G.evalT x ∈ (Highest.involutionMaximal G) ^ q) :=
  ⟨theoremA_base_arbitrary_field h,
   fun q x => mem_F_iff_evalT_mem_involutionMaximal_pow h q x⟩

/-- **Theorem A uniqueness of the multiplicative splitting over ANY char-2 field** (`v1.0.1` direct). -/
theorem theoremA_splitting_unique (h : G.Reductive)
    {φ₁ φ₂ : G.FirstExt ≃ₐ[K] G.T} (h₁ : IsSplitting G h φ₁) (h₂ : IsSplitting G h φ₂) :
    φ₁ = φ₂ :=
  IsSplitting.unique h h₁ h₂

/-- **Theorem A unique splitting existence over `[PerfectField K]`** (`v1.0.1` direct). -/
theorem theoremA_splitting_perfect [PerfectField K] (h : G.Reductive) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G h φ :=
  existsUnique_splitting_perfect h

/-- **Theorem A / `cor:field` (CONDITIONAL splitting existence over arbitrary imperfect `K`
given a Galois extension splitting `G` to a perfect-field model)** (`v1.0.1` conditional). -/
theorem theoremA_splitting_of_galois_perfect_model {L : Type} [Field L] [CharP L 2]
    [Algebra K L] [IsGalois K L]
    (h : G.Reductive)
    {k₀ A₀ : Type} [Field k₀] [CharP k₀ 2] [PerfectField k₀] [Algebra k₀ L]
    [CommRing A₀] [Algebra k₀ A₀] [Algebra.FiniteType k₀ A₀]
    (G₀ : AffineGroup k₀ A₀) (red₀ : G₀.Reductive)
    (f : (G.extendField L).Hom (G₀.extendField L))
    (g : (G₀.extendField L).Hom (G.extendField L))
    (hfg : ∀ b, g.pull (f.pull b) = b) (hgf : ∀ a, f.pull (g.pull a) = a) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G h φ :=
  existsUnique_splitting_of_separable_perfect_model h G₀ red₀ f g hfg hgf

/-- **Theorem A / `cor:field` (CONDITIONAL splitting existence over arbitrary imperfect `K`
given a matched rational open-orbit pair)** (`v1.0.1` conditional). -/
theorem theoremA_splitting_of_rational_open_pair (h : G.Reductive)
    (y : G.Point K) (hy : y ^ 2 = 1) (x : G.lie) (hx : G.rsq x = 0)
    (hexp : (CharTwo.Extension.Integration.expPoint (h.extendField (AlgebraicClosure K))
        ⟨extendLie G (AlgebraicClosure K) x, extendLie_rsq_zero G (AlgebraicClosure K) hx⟩).1 =
      extendPoint G (AlgebraicClosure K) y)
    (hopen : ∃ (F : (G.extendField (AlgebraicClosure K)).Flag) (d : F.Data)
        (n : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K))
        (hn : n ^ 2 = 1)
        (g : (G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)),
      g * n * g⁻¹ = extendPoint G (AlgebraicClosure K) y ∧
      ((G.extendField (AlgebraicClosure K)).involutionAction
          (h.extendField (AlgebraicClosure K)).smooth).OrbitRow
        (involutionEval n hn) (h.extendField (AlgebraicClosure K)).tateEvaluation.toAlgHom F d.D) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G h φ :=
  existsUnique_splitting_of_rational_open_pair h y hy x hx hexp hopen

/-- **Theorem 7.6 (`eq:constant`, constant extended Rees trivialization `H_G[t] ≃ R` given any
splitting `φ`)** (`v1.0.1` direct over `[PerfectField K]`; conditional on `φ` over imperfect `K`). -/
def theorem7_6_constantRees_of_splitting (h : G.Reductive)
    {φ : G.FirstExt ≃ₐ[K] G.T} (hφ : IsSplitting G h φ) :
    letI := polyExtAlgebra G
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  hφ.constantReesEquiv

/-- **Theorem A central isogeny compatibility over arbitrary char-2 `K`, given splittings**
(`v1.0.1` conditional on splittings over imperfect `K`; unconditional over `[PerfectField K]`). -/
theorem theoremA_central_isogeny {L : AffineGroup K A} {G' : AffineGroup K B}
    (redL : L.Reductive) (redG : G'.Reductive) {π : L.Hom G'}
    (hπ_ext : CentralIsogeny (π.scalarExtension (AlgebraicClosure K)))
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G'.FirstExt ≃ₐ[K] G'.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G' redG φG)
    (x : G'.FirstExt) :
    π.pullT (φG x) = φL (π.pullExt x) :=
  splitting_commutes_centralIsogeny_general redL redG hπ_ext hφL hφG x

/-- **Theorem A (CONDITIONAL Levi compatibility over arbitrary char-2 `K` in `v1.0.1`)**:
Explicitly assumes splittings `φL, φG`, geometric tangent injectivity `hι_inj`, and a central
subset `S` with the geometric Lie fixed-space surjectivity property `hS_lie`. -/
theorem theoremA_levi_compat_conditional {L : AffineGroup K A} {G' : AffineGroup K B}
    (redL : L.Reductive) (redG : G'.Reductive) (ι : L.Hom G')
    (hι_inj : Function.Injective (ι.scalarExtension (AlgebraicClosure K)).tangent)
    (S : Set ((L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)))
    (hS_cent : ∀ s ∈ S, ∀ g : (L.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K),
      s * g = g * s)
    (hS_lie : ∀ v : (G'.extendField (AlgebraicClosure K)).lie,
      (∀ s ∈ S, localAd ((ι.scalarExtension (AlgebraicClosure K)).point s) v = v) →
      ∃ w : (L.extendField (AlgebraicClosure K)).lie,
        (ι.scalarExtension (AlgebraicClosure K)).tangent w = v)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G'.FirstExt ≃ₐ[K] G'.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G' redG φG)
    (x : G'.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) :=
  splitting_commutes_levi_general redL redG ι hι_inj S hS_cent hS_lie hφL hφG x

/-- **Theorem A (CONDITIONAL Levi surjectivity over `[IsAlgClosed K]` in `v1.0.1`)**:
Explicitly assumes `hι_inj`, central fixed-space `S`, Donkin–Mathieu `LeviGoodRestriction`,
AND `LeviHighestSurjective`. -/
theorem theoremA_levi_surj_conditional [IsAlgClosed K]
    {L : AffineGroup K A} {G' : AffineGroup K B}
    (redL : L.Reductive) (redG : G'.Reductive) (ι : L.Hom G')
    (hι_inj : Function.Injective ι.tangent)
    (S : Set (L.Point K)) (hS_cent : ∀ s ∈ S, ∀ x : L.Point K, s * x = x * s)
    (hS_lie : ∀ v : G'.lie, (∀ s ∈ S, localAd (ι.point s) v = v) → ∃ w : L.lie, ι.tangent w = v)
    {FL : L.Flag} (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL)
    (hhighest : LeviHighestSurjective redL redG ι FL) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
      (∀ (q : ℕ) (y : L.T), y ∈ L.F q → ∃ x : G'.T, x ∈ G'.F q ∧ ι.pullT x = y) :=
  levi_surjective_of_good_and_highest redL redG ι hι_inj S hS_cent hS_lie dL hgood hhighest

end ExtTheoremA

/-! ## Main Theorem C (`thm:orbit`), `prop:cartan`, `cor:normalcone` — `v1.0.1` -/

section ExtTheoremC

open CharTwo.Extension.All CharTwo.Extension.ConstantRees
  CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
  CharTwo.Extension.OrbitGeometry CharTwo.Extension.TangentAndRees
  CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.ExtensionA204.FaceAndDoubleRees

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **Theorem C (ambient topological matching: equivariant homeomorphism `Spec k[I] ≃ₜ Spec k[N]`)**
(`v1.0.1` direct; does NOT cover reduced tangent-cone bijection, stabilizers, or local models). -/
theorem theoremC_ambient_homeo (red : G.Reductive) :
    ∃ ψ : PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone,
      ∀ (g : G.Point K) (p : PrimeSpectrum G.Involutions),
        ψ (PrimeSpectrum.comap ((G.involutionAction red.smooth).act g).toRingHom p) =
          PrimeSpectrum.comap ((G.coneAction red.smooth).act g).toRingHom (ψ p) :=
  ⟨CharTwo.Extension.All.canonicalPsiSpec_algClosed red,
   CharTwo.Extension.All.canonicalPsiSpec_algClosed_equivariant red⟩

/-- **Theorem C (CONDITIONAL orbit restriction `prop:restriction` in `v1.0.1`)**:
Explicitly assumes `hsq` (square lifting) and `hgood` (good filtration on `ker res`). -/
theorem theoremC_restriction_conditional (red : G.Reductive) (d : F.Data)
    {B_V B_Z : Type} [CommRing B_V] [Algebra K B_V] [CommRing B_Z] [Algebra K B_Z] [IsReduced B_Z]
    {X_V : G.AlgebraAction B_V} {X_Z : G.AlgebraAction B_Z}
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V)
    {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (hsq : ∀ v : B_Z, ∃ x : B_V, res x = v ^ 2)
    (hgood : GoodFiltrationSub d X_V.rep (LinearMap.ker res.toLinearMap)) :
    RestrictionResult d X_V X_Z uV hV res :=
  prop_restriction_of_good_ker red uV hV heq hsq hgood

/-- **Theorem C / `prop:tangent` (CONDITIONAL descent of symbols to restriction images in `v1.0.1`)**:
Explicitly assumes `I_Z.IsRadical` and `IsDilationStableConeIdeal`, and concerns restriction
images `AZ I_Z` / `AZ₀ red φ I_Z` rather than full invariant rings `k[Z]^{G₁}`. -/
def theoremC_orbit_symbols_conditional (red : G.Reductive)
    {φ : G.FirstExt ≃ₐ[K] G.T} (hφ : IsSplitting G red φ)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ : IsDilationStableConeIdeal G (psiIdeal red φ I_Z)) :
    Symbol.Gr (FZ I_Z) ≃ₐ[K] AZ₀ red φ I_Z :=
  grFZEquivAZ₀_of_dilationStable red hφ hI hJ

/-- **Proposition 7.1 (`prop:cartan`, full self-dual face lattice only in `v1.0.1`)**:
Unconditional degree-graded canonical generator on `cartanFace d J`. -/
theorem prop7_1_full_face_canonical (red : G.Reductive) (d : F.Data)
    {J : Finset F.P} (hJ : OppositionStable d J) :
    ∃ e : CharTwo.Canonical.Omega (faceDegreeGrading d J).indexed (D_J d J) (d.degree (deltaFace d J)),
      CharTwo.Canonical.Generates e :=
  cartanFace_degree_canonical_unconditional d J red hJ

/-- **Corollary 9.4 (`cor:normalcone`, generic reducedness of the full involution tangent cone only
in `v1.0.1`)** (`v1.0.1` direct for `Z = I` generically; normal-locus reducedness is in the overlay). -/
theorem cor9_4_full_involution_generic_reduced (red : G.Reductive) :
    let n := Highest.involutionMaximal G
    let A_I := (G.involutionAction red.smooth).firstInvariants
    letI : IsDomain (Symbol.Gr (subFilt n A_I)) := grSubFilt_isDomain red
    letI : (Ideal.span ({Family.t K (subFilt n A_I)} : Set (reesA K n A_I))).IsPrime :=
      span_t_isPrime n A_I
    letI := reesSAtTAlgebraOverAAtT (K := K) n A_I
    letI := tangentConeGenericAlgebra (K := K) n A_I
    Module.Free (Localization.AtPrime (Ideal.span ({Family.t K (subFilt n A_I)} : Set (reesA K n A_I))))
      (reesSAtT K n A_I) ∧
    Module.Finite (FractionRing (Symbol.Gr (subFilt n A_I))) (tangentConeGeneric K n A_I) ∧
    IsReduced (tangentConeGeneric K n A_I) :=
  cor_normalcone_involution_generically_reduced red

end ExtTheoremC

/-! ## Main Theorem D (`thm:exponential`, L409–446) — `v1.0.1` -/

section ExtTheoremD

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
  CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

/-- **Theorem D (bijective equivariant point correspondence `E : N(k) ≃ I(k)` recovering `φ`)**
(`v1.0.1` direct; note `v1.0.1` proves `E_x : 𝔾_a → G` ONLY on the open cascade orbit `X` via
`expPoint_line_X` / `expPoint_unique_on_open_orbit`, NOT for arbitrary `x ∈ N(k)`). -/
theorem theoremD_point_correspondence (red : G.Reductive) :
    Function.Bijective (expPoint red) ∧
    (∀ (h : G.Point K) (x : {v : G.lie // G.rsq v = 0}),
      (expPoint red ⟨localAd h x.1, by rw [localAd_sq, x.2, map_zero]⟩).1 =
        h * (expPoint red x).1 * h⁻¹) ∧
    (∀ (x : {v : G.lie // G.rsq v = 0}) (a : G.FirstExt),
      involutionEval (expPoint red x).1 (expPoint red x).2
        (red.tateEvaluation (canonicalSplittingAlgClosed red a)).val =
      coneEval x.1 x.2 (red.extEvaluation a).val) :=
  ⟨(expEquiv red).bijective,
   fun h x => expPoint_equivariant red h x,
   fun x a => expPoint_pullback_eq_splitting red x a⟩

/-- **Theorem D (unconditional implication core in `v1.0.1`)**:
`(4)` is `CascadeCorootsMod2Indep` (not Dynkin classification) and `(5)` requires an equivariant
integral birational domain extension with good filtrations for every flag. -/
theorem theoremD_unconditional_core (red : G.Reductive) :
    (ExpIsVarietyIso red → HasDominantEquivariantRationalMapSymm red) ∧
    (ExpIsVarietyIso red → ExpActsTriviallyOnKerAd red) ∧
    (ExpIsVarietyIso red → AbstractVarietyIso K G) ∧
    (AbstractVarietyIso K G → StableAbstractVarietyIso K G) ∧
    (StableAbstractVarietyIso K G → A1Contractible K G.Involutions) ∧
    (HasDominantEquivariantRationalMapSymm red → CascadeCorootsMod2Indep red) ∧
    (ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red) ∧
    (ConeOrNormHasGoodFiltration red → CascadeCorootsMod2Indep red) ∧
    (CascadeCorootsMod2Indep red →
      ∀ (F : G.Flag) (d : F.Data), AntiFixedCocharEqCascadeSpan d ∧ NoExtraLongNegatedRoot d) :=
  thm_exponential_unconditional_core red

/-- **Theorem D (CONDITIONAL 7-way equivalence in `v1.0.1`)**:
Explicitly assumes `hAC_lift : (4) → (2) ∧ (5)` and `hContraction : A1Contractible → (4)`. -/
theorem theoremD_seven_way_conditional (red : G.Reductive)
    (hAC_lift : CascadeCorootsMod2Indep red →
      ExpIsVarietyIso red ∧ ConeOrNormHasGoodFiltration red)
    (hContraction : A1Contractible K G.Involutions → CascadeCorootsMod2Indep red) :
    List.TFAE
      [ HasDominantEquivariantRationalMapSymm red,
        ExpIsVarietyIso red,
        ExpActsTriviallyOnKerAd red,
        CascadeCorootsMod2Indep red,
        ConeOrNormHasGoodFiltration red,
        AbstractVarietyIso K G,
        StableAbstractVarietyIso K G ] :=
  thm_exponential_six_way red hAC_lift hContraction

attribute [local instance] PGL2.finite_type SL2.finite_type in
/-- **Theorem D (unconditional concrete rank-one witnesses `SL₂` and `PGL₂`)** (`v1.0.1` direct). -/
theorem theoremD_rank1_witnesses (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (HasDominantEquivariantRationalMapSymm (SL2.reductive K) ∧
      ExpIsVarietyIso (SL2.reductive K) ∧
      ExpActsTriviallyOnKerAd (SL2.reductive K) ∧
      CascadeCorootsMod2Indep (SL2.reductive K) ∧
      ConeOrNormHasGoodFiltration (SL2.reductive K) ∧
      AbstractVarietyIso K (SL2.group K) ∧
      StableAbstractVarietyIso K (SL2.group K)) ∧
    (¬ HasDominantEquivariantRationalMapSymm (PGL2.reductive K) ∧
      ¬ ExpIsVarietyIso (PGL2.reductive K) ∧
      ¬ ExpActsTriviallyOnKerAd (PGL2.reductive K) ∧
      ¬ CascadeCorootsMod2Indep (PGL2.reductive K) ∧
      ¬ ConeOrNormHasGoodFiltration (PGL2.reductive K) ∧
      ¬ AbstractVarietyIso K (PGL2.group K) ∧
      ¬ StableAbstractVarietyIso K (PGL2.group K)) :=
  ⟨sl2_all_six_conditions_hold K, pgl2_all_conditions_fail K⟩

end ExtTheoremD

/-! ## Section 11: Poincaré Series (`§11.1`) and Parabolic Restriction (`prop:parabolic`) — `v1.0.1` -/

section ExtSection11

open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
  CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicWeylLift

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **§11.1 (`SL₃` explicit Poincaré numerator and Castelnuovo–Mumford regularity)** (`v1.0.1` direct). -/
theorem sec11_poincare_SL3 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    let G3 := CharTwo.SL3.group K
    let d3 := CharTwo.SL3.stdData K
    d3.D = 4 ∧ d3.f = 0 ∧
    Module.finrank K (G3.Hq 2) = 8 ∧
    (∀ a : ℕ, G3.Hq (2 * a + 1) = ⊥) ∧
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ),
      (1 - seriesT ^ 2) ^ 4 * hilbSeries G3.internalGrading = ofPoly (numPolyZ w) ∧
      numPoly w = 1 + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 4 ∧
      (numPoly w).eval 1 = 6 ∧
      HasConeDegree (coneGradingReg G3) 4 6 ∧
      ((∀ (p : ℕ) (q : ℤ), Nontrivial (CharTwo.Canonical.LocalCohomology G3.cupGrading p q) →
        p = 4 ∧ q ≤ -4 ∧ (p : ℤ) + q ≤ 0) ∧
       Nontrivial (CharTwo.Canonical.LocalCohomology G3.cupGrading 4 (-4))) :=
  poincare_SL3 K

/-- **§11.1 (`SL₄` explicit numerator — CONDITIONAL on `dim H² = 21, dim H⁴ = 168` in `v1.0.1`)**. -/
theorem sec11_poincare_SL4_conditional (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (h2 : Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq 2) = 21)
    (h4 : Module.finrank K ((CharTwo.G2SL4.SL4.group K).Hq 4) = 168) :
    let G4 := CharTwo.G2SL4.SL4.group K
    let hSL4 : Polynomial ℕ :=
      1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 + 13 * Polynomial.X ^ 6 + Polynomial.X ^ 8
    (1 - seriesT ^ 2) ^ 8 * hilbSeries G4.internalGrading =
      ofPoly (hSL4.map (Nat.castRingHom ℤ)) ∧
    hSL4.eval 1 = 56 ∧
    HasConeDegree (coneGradingReg G4) 8 28 :=
  poincare_SL4_explicit K h2 h4

/-- **Proposition 11.8 (`prop:parabolic`, `v1.0.1` polynomial-model surjectivity)**:
Unconditional for `q ≤ 1`, `q = 2` nonzero weights, Borel `J = ∅`, and `J = Δ`;
reduces `q = 2` weight `0` to Levi restriction (discharged unconditionally for all root systems
in `AstraSprint.ZeroT`). -/
theorem prop11_8_parabolic_v101 {d : F.Data} (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ CharTwo.AffineGroup.Flag.Data.simpleRoots d.roots) :
    let hΦ := signedRoots_isClosedRootSet d
    let hSJ := parabolicRoots_isClosedRootSet h.support hd hJ
    let hLJ := leviRoots_isClosedRootSet h.support hd hJ
    (∀ q ≤ 1, ∀ y ∈ (subD p h ht hSJ).piece
        (MvPolynomial.homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht hΦ).piece
          (MvPolynomial.homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    (∀ μ : F.P, μ ≠ 0 → ∀ y ∈ Hqw p h ht hSJ 2 μ,
      ∃ x ∈ Hqw p h ht hΦ 2 μ, resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    ((∀ y ∈ (subD p h ht hSJ).piece
        (MvPolynomial.homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K 2),
      ∃ x ∈ (subD p h ht hΦ).piece
          (MvPolynomial.homogeneousSubmodule (SubIndex F d.signedRoots) K 2),
        resH p h ht hSJ hΦ hSJ.subset x = y) ↔
      (∀ y ∈ Hqw p h ht hLJ 2 0,
        ∃ x ∈ Hqw p h ht hΦ 2 0, resH p h ht hLJ hΦ hLJ.subset x = y)) ∧
    (J = ∅ → ∀ q ≤ 2, ∀ y ∈ (subD p h ht hSJ).piece
        (MvPolynomial.homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht hΦ).piece
          (MvPolynomial.homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht hSJ hΦ hSJ.subset x = y) ∧
    (J = CharTwo.AffineGroup.Flag.Data.simpleRoots d.roots → ∀ q : ℕ, ∀ y ∈ (subD p h ht hSJ).piece
        (MvPolynomial.homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht hΦ).piece
          (MvPolynomial.homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht hSJ hΦ hSJ.subset x = y) :=
  parabolic_restriction_surjective_low_degrees red p h ht hd hJ

end ExtSection11

end
end Rev59.Release
