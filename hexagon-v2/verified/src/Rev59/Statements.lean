import Rev59.ReleaseOnly
import AstraSprint.GeometricLevi
import AstraSprint.Levi
import AstraSprint.Grading
import Rev59.LeviExtensions
import AstraSprint.Local52
import AstraSprint.Coefficient52
import AstraSprint.Folding
import AstraSprint.FoldingLifts
import AstraSprint.FoldingDescent
import AstraSprint.FaceTransfer
import AstraSprint.FaceCanonical
import AstraSprint.NormalCone
import AstraSprint.OrbitClosure
import AstraSprint.Lines
import AstraSprint.TheoremD
import AstraSprint.ZeroT
import AstraSprint.SL4Numerator
import AstraSprint.SL4G2Frame

/-!
# Revision-specific statement map for the 59-page manuscript (`baseline/manuscript.tex`)

This file builds strictly on top of `Rev59.ReleaseOnly` (which imports ONLY the public tag
`v1.0.1`, commit `fe7417b63474fbeb801fcc67e7f492a2a83713c7`) together with the verified private
overlay modules in `work/src/AstraSprint/` and `work/src/Rev59/`.

Conventions enforced throughout:
- Every theorem preserves the exact quantifiers, ground-field assumptions, and formal model
  definitions of the underlying verified result.
- **No conditional check is ever reported as verifying an unconditional printed statement:**
  every additional mathematical hypothesis (e.g., `LeviGoodRestriction`, `IsIntegrallyClosed G.Cone`,
  `hAC_lift`, `hContraction`, `(Scalable, BorelDenseAt, TorusDetected)`, subgroup hom `ι : P.Hom G`,
  `ChevalleyNormalized`) is explicitly written as a parameter in the theorem type.
- Public `v1.0.1` results live in `Rev59.Release` (`Rev59/ReleaseOnly.lean`); newly verified
  private overlay upgrades live in `Rev59.Overlay` below.
-/
namespace Rev59.Overlay
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CharTwo CharTwo.AffineGroup

/-! ## 1. Main Theorem A (`thm:main`, L233–260) and Corollary 7.5 (`cor:field`, L1919–1952) -/

section TheoremAUpgrades

open CharTwo.Extension.ConstantRees CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.SplittingUpgrades
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Grading
open Rev59.LeviExtensions

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- **[Overlay — Unconditional over `[PerfectField K]`; conditional on splittings over imperfect `K`]**
**Theorem A / `cor:field` (Levi compatibility of the multiplicative splitting)**:
Eliminates `v1.0.1`'s infinitesimal tangent-injectivity and central fixed-space assumptions,
requiring only the pure algebraic-group Levi condition `IsLevi (ι.scalarExtension K̄)`
(closed immersion whose geometric image is a torus centralizer). -/
theorem theoremA_levi_splitting_compat_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG) (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) :=
  splitting_levi_field redL redG ι hι hφL hφG x

/-- **[Overlay — Unconditional over `[PerfectField K]`]**
Canonical Levi splitting compatibility over any perfect field of characteristic 2. -/
theorem theoremA_levi_splitting_compat_perfect [PerfectField K]
    (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (x : G.FirstExt) :
    ι.pullT (canonicalSplittingPerfect redG x) = canonicalSplittingPerfect redL (ι.pullExt x) :=
  splitting_levi_perfect redL redG ι hι x

/-- **[Overlay — Unconditional over `[IsAlgClosed K]`]**
Discharges `LeviHighestSurjective` unconditionally for every geometric Levi `IsLevi ι`. -/
theorem theoremA_levi_highest_surjective [IsAlgClosed K]
    (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G) (hι : IsLevi ι) (FL : L.Flag) :
    LeviHighestSurjective redL redG ι FL :=
  highest_surjective redL redG ι hι FL

/-- **[Overlay — Conditional ONLY on Donkin–Mathieu `LeviGoodRestriction`]**
**Theorem A / `cor:field` (Levi surjectivity and `F`-strictness over an ARBITRARY char-2 field)**:
Discharges `hι_inj`, `hS_lie`, and `LeviHighestSurjective` from `v1.0.1`; the sole remaining
assumption is Donkin–Mathieu good restriction after algebraic closure. -/
theorem theoremA_levi_surjective_field_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {F : (L.extendField (AlgebraicClosure K)).Flag} (d : F.Data)
    (hgood : LeviGoodRestriction (redG.extendField (AlgebraicClosure K))
      (ι.scalarExtension (AlgebraicClosure K)) d) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
      (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) :=
  surjective_field_of_good redL redG ι hι d hgood

/-- **[Overlay — Unconditional over ANY (including imperfect) char-2 field `K`]**
**Theorem A / `cor:field` (automatic grading and kernel vanishing for Levi-equivariant maps)**:
Every `L`-equivariant `K`-algebra map `f : H_G → H_L` is automatically graded and vanishes on
`ker(ι.pullExt)` over an arbitrary field of characteristic 2, with zero Donkin–Mathieu assumption. -/
theorem theoremA_automatic_grading_arbitrary_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) :=
  automatic_grading_field redL redG ι hι f hf

/-- **[Overlay — Unconditional over ANY `[PerfectField K]`]**
**Theorem A / `cor:field` (unique graded factorization through Levi restriction)**:
Over any perfect field of characteristic 2, every `L`-equivariant `f : H_G → H_L` is graded,
kills `ker(ι.pullExt)`, and factors uniquely through `ι.pullExt` via a graded `L`-equivariant
endomorphism `ψ` of `H_L`, with zero Donkin–Mathieu assumption. -/
theorem theoremA_levi_factorization_perfect [PerfectField K]
    (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt :=
  factorization_perfect redL redG ι hι f hf

/-- **[Overlay — Conditional ONLY on geometric `LeviGoodRestriction` over arbitrary imperfect `K`]**
Unique graded Levi factorization over an arbitrary (possibly imperfect) field of characteristic 2. -/
theorem theoremA_levi_factorization_field_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {F : (L.extendField (AlgebraicClosure K)).Flag} (d : F.Data)
    (hgood : LeviGoodRestriction (redG.extendField (AlgebraicClosure K))
      (ι.scalarExtension (AlgebraicClosure K)) d)
    (f : G.FirstExt →ₐ[K] L.FirstExt) (hf : L.extAction.Over G.extAction ι f) :
    (∀ (q : ℕ) (a : G.FirstExt), a ∈ G.FirstExtq q → f a ∈ L.FirstExtq q) ∧
    (∀ a : G.FirstExt, ι.pullExt a = 0 → f a = 0) ∧
    ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
      (∀ (q : ℕ) (b : L.FirstExt), b ∈ L.FirstExtq q → ψ b ∈ L.FirstExtq q) ∧
      f = ψ.comp ι.pullExt :=
  factorization_field_of_good redL redG ι hι d hgood f hf

end TheoremAUpgrades

/-! ## 2. Main Theorem B (`thm:weights`, L319–320) — Good Levi Kernel -/

section TheoremBUpgrades

open CharTwo.ExtensionA204.SplittingUpgrades CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint.Levi Rev59.LeviExtensions

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- **[Overlay — Conditional ONLY on Donkin–Mathieu `LeviGoodRestriction`]**
**Theorem B (good `L`-filtration on the kernel of Levi restriction, L319–320)**:
For both `R = H_G^{(-1)}` and `R = T_G^{(-1)}`, the kernel of Levi restriction admits a
good `L`-filtration (`GoodFiltrationSub`), proved via the countable-dimensional Lemma 3.1(2)
construction. Completely absent from `v1.0.1`; sole remaining input is `LeviGoodRestriction`. -/
theorem theoremB_levi_good_kernel_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL) :
    Nonempty (GoodFiltrationSub dL ((G.extUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap)) ∧
    Nonempty (GoodFiltrationSub dL ((G.tateUntwist redG.smooth).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullT).toLinearMap)) :=
  levi_good_kernel_of_good redL redG ι hι dL hgood

end TheoremBUpgrades

/-! ## 3. Supporting Propositions: Lemma 5.2, Proposition 6.1, Lemma 6.3, Proposition 7.1 -/

section SupportingPropositions

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **[Overlay — Unconditional]** **Lemma 5.2 (`lem:long`, stalk domain & dimension clause)**
at every root vector (pre-A/B) and at every square-zero vector / closed point of `Spec H_G`
(post-A/B). Note: the rational slice `s` / étale charts for general Weyl involutions remain open. -/
theorem lem5_2_ext_stalks (d : F.Data) (red : G.Reductive) :
    (∀ {x : G.lie} (h : F.T.RootVector x),
      IsDomain (CharTwo.Local.At
        (CharTwo.Hexagon.Local52.extPoint x (CharTwo.Hexagon.Local52.root_square d red h))) ∧
      ringKrullDim (CharTwo.Local.At
        (CharTwo.Hexagon.Local52.extPoint x (CharTwo.Hexagon.Local52.root_square d red h))) = ↑d.D) ∧
    (∀ (x : G.lie) (hx : G.rsq x = 0),
      IsDomain (CharTwo.Local.At (CharTwo.Hexagon.Local52.extPoint x hx)) ∧
      ringKrullDim (CharTwo.Local.At (CharTwo.Hexagon.Local52.extPoint x hx)) = ↑d.D) :=
  ⟨fun h => CharTwo.Hexagon.Local52.root_ext d red h,
   fun x hx => CharTwo.Hexagon.Local52.square_zero_ext d red x hx⟩

/-- **[Overlay — Unconditional]** **Proposition 6.1 (`prop:fixed-vector`, L1412–1416)**:
For any cascade parameters `r`, there is a unique affine group-scheme homomorphism
`φ : additiveLine K → G` (`𝔾_a → G`) realizing the corrected cascade curve with velocity `X`,
universal test-algebra dilation over all commutative `K`-algebras `R`, `y_* ∈ G · n`, and
equality of reduced stabilizers `J_{y_*} = J_X`. (Proved via the `NCompatFrame` route rather
than the manuscript's quadratic form `q_y` + folding.) -/
theorem prop6_1_corrected_curve (d : F.Data) (red : G.Reductive) (r : d.CascadeParameters) :
    ∃! φ : (CharTwo.AstraSprint.additiveLine K).Hom G,
      CharTwo.AstraSprint.Corrects red r φ :=
  CharTwo.AstraSprint.unique_correction red r

/-- **[Overlay — Unconditional]** **Lemma 6.3 (`lem:rigid`, L1592–1596)**:
For `v ∈ g^{J_X}`: `η`-weight zero implies centrality, `Ad(η(s)^{-1}) v = a + s² b` with `a`
central, and `v ∈ N^{J_X}` iff `Ad(η(s)^{-1}) v = s² v`. -/
theorem lem6_3_rigidity (d : F.Data) (red : G.Reductive) (r : d.CascadeParameters)
    {v : G.lie} (hfix : ∀ g : G.Point K, localAd g r.X = r.X → localAd g v = v) :
    (∃ a b : G.lie, (∀ g : G.Point K, localAd g a = a) ∧
      ∀ z : Kˣ, localAd (F.T.τ (Lattice.cocharacter d.η z))⁻¹ v = a + (z : K) ^ 2 • b) ∧
    (G.rsq v = 0 ↔
      ∀ z : Kˣ, localAd (F.T.τ (Lattice.cocharacter d.η z))⁻¹ v = (z : K) ^ 2 • v) :=
  ⟨CharTwo.AstraSprint.Grading.affine_eta red r hfix,
   ⟨CharTwo.AstraSprint.Grading.nilpotent_scales red r hfix,
    CharTwo.AstraSprint.Grading.scales_nilpotent red r hfix⟩⟩

/-- **[Overlay — Unconditional for finite-index face sublattices containing `δ_J`]**
**Proposition 7.1 (`prop:cartan`, L1651–1664)**:
Covers ALL ring properties (`IsDomain`, `FiniteType`, `IsIntegrallyClosed`, `StronglyFRegular`,
`Gorenstein`, `dim = D(J)`), the height Rees ring `W.rees` (`dim = D(J) + 1`), and graded
canonical module generators in degrees `h(δ_J)` and `d(δ_J)` for ANY finite-index sublattice
`L ⊆ P` containing `δ_J` (including even index, without 2-saturation), and for ANY filtered
deformation `R` with associated graded `sections d J L`.
Caveats vs printed Prop. 7.1: takes `Transfer.Height`/`Transfer.Associated` directly rather than
deriving it from `GoodFiltration + R^U ≃ k[Λ_J']`, and does not assert `G`-invariance of `e`. -/
theorem prop7_1_finite_index_face (d : F.Data) (red : G.Reductive)
    (J : Finset F.P) (L : AddSubgroup F.P)
    (hJ : CharTwo.Extension.FaceData.OppositionStable d J)
    (hL : CharTwo.AstraSprint.LatticeCut.finiteIndex (CharTwo.Extension.FaceData.face d J) L)
    (hLδ : CharTwo.Extension.FaceData.deltaFace d J ∈ L) :
    CharTwo.AstraSprint.RingProperties K (CharTwo.AstraSprint.FaceRegular.sections d J L)
      (CharTwo.Extension.FaceData.D_J d J) ∧
    (∃ e : CharTwo.Canonical.Omega
        (CharTwo.AstraSprint.FaceRegular.heightGrading d J L).indexed
        (CharTwo.Extension.FaceData.D_J d J)
        (d.height (CharTwo.Extension.FaceData.deltaFace d J)),
      CharTwo.Canonical.Generates e) ∧
    (∃ e : CharTwo.Canonical.Omega
        (CharTwo.AstraSprint.FaceRegular.degreeGrading d J L).indexed
        (CharTwo.Extension.FaceData.D_J d J)
        (d.degree (CharTwo.Extension.FaceData.deltaFace d J)),
      CharTwo.Canonical.Generates e) :=
  ⟨CharTwo.AstraSprint.FaceRegular.sections_properties d J L red hJ hL hLδ,
   CharTwo.AstraSprint.FaceRegular.sections_canonical d J L red hJ hL hLδ⟩

end SupportingPropositions

/-! ## 4. Main Theorem C (`thm:orbit`, L360–388) and Corollary 9.4 (`cor:normalcone`, L2780–2784) -/

section TheoremCUpgrades

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **[Overlay — Unconditional for the full involution variety `Z = I`]**
**Corollary 9.4 (`cor:normalcone`, sentence 1 for `Z = I`)**:
The local ring of the actual scheme tangent cone `gr_{n_1} k[I]` is reduced at EVERY prime
lying over a normal prime of `k[N]`; if `k[N]` is globally normal, `gr_{n_1} k[I] ≃ₐ[K] k[N]`
and the initial ideal of `I` at `1` equals the radical defining ideal of `N`.
Not covered: proper orbit closures `Z ⊊ I` and sentence 2 (normality/Gorenstein transfer to `Z`). -/
theorem cor9_4_normal_locus_full_involution (red : G.Reductive) :
    (∀ (p : Ideal G.Cone) [p.IsPrime],
      IsIntegrallyClosed (Localization.AtPrime p) →
      IsReduced (Localization.AtPrime (p.comap
        (CharTwo.ExtensionA204.FaceAndDoubleRees.grAdicToCone red).toRingHom))) ∧
    (IsIntegrallyClosed G.Cone →
      Nonempty (CharTwo.Symbol.Gr (CharTwo.Symbol.adic (CharTwo.Highest.involutionMaximal G)) ≃ₐ[K]
        G.Cone) ∧
      CharTwo.Highest.involutionInitialIdeal G red.smooth = G.polyD.equations.radical) :=
  ⟨fun p _ hn => CharTwo.AstraSprint.reduced_over_normal_locus red p hn,
   fun hn => ⟨⟨CharTwo.AstraSprint.tangentEquivOfNormal red hn⟩,
     CharTwo.AstraSprint.initial_eq_radical_of_normal red hn⟩⟩

/-- **[Overlay — Conditional on `(Scalable, BorelDenseAt, TorusDetected)` for `x ∈ N(k)`]**
**Theorem C (Lie orbit closures: surjectivity, face filtration, eq. `(eq:orbit)`) and
§11.1 (orbit Poincaré numerator & canonical shift)**:
Eliminates `J`, `OppositionStable`, `GoodFiltrationSub`, `HaboushPowerLift`, and `Transfer.Split`
as assumptions on actual nilpotent orbit closures `Coord hx = k[N] / I(G · x)`. -/
theorem theoremC_nilpotent_orbit_closure_and_poincare (red : G.Reductive) (d : F.Data)
    {x : G.lie} (hx : G.rsq x = 0)
    (hs : CharTwo.AstraSprint.Orbit.Scalable x)
    (hb : CharTwo.AstraSprint.Orbit.BorelDenseAt red.smooth F hx)
    (ht : CharTwo.AstraSprint.Orbit.TorusDetected red.smooth d hx) :
    CharTwo.AstraSprint.Orbit.Covered red d hx :=
  CharTwo.AstraSprint.Orbit.covered_of_detected red d hx hs hb ht

end TheoremCUpgrades

/-! ## 5. Main Theorem D (`thm:exponential`, L409–429) -/

section TheoremDUpgrades

open CharTwo.Extension.Integration CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

/-- **[Overlay — Unconditional for EVERY `x ∈ N(k)` across ALL orbits!]**
**Theorem D (line integration `E_x : 𝔾_a → G`, L410–412)**:
For EVERY square-zero vector `x ∈ N(k)` (without choosing orbit representatives), there is a
unique `G.Arc K` specializing to `t ↦ E(tx)` with derivative `x`, yielding a functorial group
homomorphism `(R, +) → G(R)` of involutions for every commutative `K`-algebra `R`.
Uniqueness of `E` itself is proved on the entire dense orbit (`expPoint_unique_on_dense_orbit`)
and globally among Frobenius-regular maps (`expPoint_unique_of_arcs_and_frob_regular`); global
uniqueness on arbitrary non-open orbits without Frobenius regularity still awaits `prop:representatives`. -/
theorem theoremD_all_orbit_line_integration (red : G.Reductive) (x : Null G) :
    ∃! c : G.Arc K,
      c.tangent = x.val ∧
      (∀ t : K, c.specialize t = line red x t) ∧
      (∀ (R : Type) [CommRing R] [Algebra K R],
        atTest c (0 : R) = 1 ∧
        (∀ r s : R, atTest c (r + s) = atTest c r * atTest c s) ∧
        (∀ z : R, (atTest c z) ^ 2 = 1)) ∧
      (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
        (f : R →ₐ[K] S) (z : R), Point.extend f (atTest c z) = atTest c (f z)) ∧
      (∀ t : K, atTest c t = c.specialize t) :=
  line_group_scheme_hom red x

/-- **[Overlay — Unconditional, classification-free!]**
**Theorem D (upgraded unconditional equivalence core)**:
Upgrades `v1.0.1`'s `thm_exponential_unconditional_core` by proving unconditionally and without
Dynkin classification:
- `(4) ↔ (1)` in BOTH directions (`N ⇢ I` and `I ⇢ N`),
- `(4) ↔ (3_single_point)` at one dense-orbit point, and
- `(d.f = 0) → (5)` (good filtration on normalization at defect zero).
Remaining open inputs for full Theorem D: `(4) → (2)` (`ExpIsVarietyIso`), `(4) → (5)` when
`a = 0 < f`, `hContraction` (`Pic`/`CH₀`), Dynkin classification `(4)`, and orbit/imperfect-field refinements. -/
theorem theoremD_upgraded_unconditional_core (red : G.Reductive) :
    (ExpIsVarietyIso red → HasDominantEquivariantRationalMapSymm red) ∧
    (ExpIsVarietyIso red → ExpActsTriviallyOnKerAd red) ∧
    (ExpIsVarietyIso red → AbstractVarietyIso K G) ∧
    (AbstractVarietyIso K G → StableAbstractVarietyIso K G) ∧
    (StableAbstractVarietyIso K G → A1Contractible K G.Involutions) ∧
    (HasDominantEquivariantRationalMapSymm red ↔ CascadeCorootsMod2Indep red) ∧
    ((DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∧
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth)) ↔
      CascadeCorootsMod2Indep red) ∧
    ((∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x) ↔ CascadeCorootsMod2Indep red) ∧
    (ExpActsTriviallyOnKerAd red → CascadeCorootsMod2Indep red) ∧
    (ConeOrNormHasGoodFiltration red → CascadeCorootsMod2Indep red) ∧
    ((∃ (F : G.Flag) (d : F.Data), d.f = 0) → ConeOrNormHasGoodFiltration red) ∧
    (CascadeCorootsMod2Indep red →
      ∀ (F : G.Flag) (d : F.Data), AntiFixedCocharEqCascadeSpan d ∧ NoExtraLongNegatedRoot d) :=
  thm_exponential_upgraded_core red

end TheoremDUpgrades

/-! ## 6. Section 11: Unconditional `SL₄` / `G₂` Poincaré Numerators & General Proposition 11.8 -/

section Section11Upgrades

open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
  CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.AstraSprint.SL4 CharTwo.AstraSprint.ZeroT

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- **[Overlay — 100% Unconditional!]**
**§11.1 (`SL₄` explicit Poincaré numerator, `h(1) = 56`, `deg N_{SL₄} = 28`)**:
Discharges the `dim H² = 21, dim H⁴ = 168` hypotheses of `v1.0.1`'s `poincare_SL4_explicit`
via kernel-checked (`decide +kernel`, zero `native_decide`) sparse elimination over `𝔽₂`. -/
theorem sec11_explicit_SL4 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (1 - seriesT ^ 2) ^ 8 * hilbSeries (CharTwo.G2SL4.SL4.group K).internalGrading =
      ofPoly (Polynomial.map (Nat.castRingHom ℤ) numerator) ∧
    Polynomial.eval 1 numerator = 56 ∧
    HasConeDegree (coneGradingReg (CharTwo.G2SL4.SL4.group K)) 8 28 :=
  explicit_SL4 K

/-- **[Overlay — 100% Unconditional for EVERY abstract simply connected reductive `G` of type `G₂`!]**
**§11.1 & Example 11.5 (`ex:change-type`: `g₂ ≃ psl₄`, `Hilb(H_{G₂}) = Hilb(H_{SL₄})`,
explicit numerator `1 + 13s + 28s² + 13s³ + s⁴`, `deg N_{G₂} = 14`)**:
Discharges `v1.0.1`'s `LieIsoPsl4 G` and numerical hypotheses unconditionally via `SL4G2Frame`. -/
theorem sec11_explicit_abstract_G2 (red : G.Reductive) {d : F.Data}
    (ht : CharTwo.DegreeTable.HasType d CharTwo.DegreeTable.typeG2)
    (sc : CharTwo.DegreeTable.SimplyConnected ht) :
    hilbSeries G.internalGrading = hilbSeries (CharTwo.G2SL4.SL4.group K).internalGrading ∧
    (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
      ofPoly (Polynomial.map (Nat.castRingHom ℤ) numerator) ∧
    HasConeDegree (coneGradingReg G) 8 14 :=
  explicit_G2 K G red ht sc

/-- **[Overlay — 100% Unconditional across ALL root systems (`A, B, C, D, E, F₄, G₂`)!]**
**Proposition 11.8 (`prop:parabolic`, polynomial model, all `q ≤ 2`, all standard parabolics `J`)**:
Eliminates `SimplyLaced`, `LeviGoodRestriction`, `LeviHighestSurjective`, and `ι_L` completely. -/
theorem prop11_8_parabolic_all_types {d : F.Data} (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ CharTwo.AffineGroup.Flag.Data.simpleRoots d.roots) :
    let Φ := signedRoots_isClosedRootSet d
    let P := parabolicRoots_isClosedRootSet h.support hd hJ
    ∀ q ≤ 2, ∀ y ∈ (subD p h ht P).piece
        (MvPolynomial.homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht Φ).piece
          (MvPolynomial.homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht P Φ P.subset x = y :=
  general_parabolic red p h ht hd hJ

/-- **[Overlay — ALL root systems (`A, B, C, D, E, F₄, G₂`), group-level `FirstExtq`]**
**Proposition 11.8 (`prop:parabolic`, actual `FirstExtq q`, `q ≤ 2`)**:
Requires ONLY a finite-type parabolic subgroup morphism `ι : P.Hom G` with injective tangent and
Lie range `subLie p (parabolicRoots d J)`. No `SimplyLaced`, no `LeviGoodRestriction`, no
`LeviHighestSurjective`, and no separate Levi subgroup `ι_L`. -/
theorem prop11_8_firstExt_all_types {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} (ι : P.Hom G) {d : F.Data} (red : G.Reductive)
    (p : d.RootGroups) (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ CharTwo.AffineGroup.Flag.Data.simpleRoots d.roots)
    (hinj : Function.Injective ι.tangent)
    (hrange : LinearMap.range ι.tangent =
      subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y :=
  general_firstExt ι red p h ht hd hJ hinj hrange

end Section11Upgrades

end
end Rev59.Overlay
