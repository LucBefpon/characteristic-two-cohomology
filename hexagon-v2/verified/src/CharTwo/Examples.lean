import CharTwo.SymbolSL
import CharTwo.SymbolPGL
import CharTwo.ExampleGL2
import CharTwo.ExamplePGL2Cotner
import CharTwo.ExampleCoupled
import CharTwo.ExampleSL3
import CharTwo.DegreeTableAudit
import CharTwo.ExampleSp4
import CharTwo.ExampleG2SL4
import CharTwo.ExampleSpin

/-!
# Explicit examples, remarks and degree tables (`degrees.tex`, `orbits.tex`, `introduction.tex`)

This umbrella module bundles all concrete calculations, counterexamples and
classification-level degree tables from the manuscript into a single closed
proposition `CharTwo.ExamplesStatement` proved by `CharTwo.examples`:

1. Rank-one examples (`ex:sl2`, `introduction.tex` L111–132, `degrees.tex` L126–171):
   `SL₂`, `PGL₂`, and `GL₂` (including `SL₂ × G_m → GL₂ → PGL₂`, `t₀ = 1, f = 0`,
   and `H_{GL₂} = k[N_{GL₂}]²` vs `PGL₂` where `t₀ = 0, f = 1` and `uv` is a nonsquare).
2. Cotner's `PGL₂` involution locus (`orbits.tex` L228–236):
   `I_{PGL₂} ≃ ℙ² \ {a² = bc}`, `ClassGroup(k[I_{PGL₂}]) ≃ ℤ/2ℤ` vs
   `ClassGroup(k[N_{PGL₂}]) = 0`, and non-isomorphism of `I_{PGL₂}` and `N_{PGL₂}`.
3. Coupled central quotient `G = (SL₂ × SL₂) / μ₂^diag` (`degrees.tex` L173–181):
   even-total-degree 4-variable polynomial algebra, weight monoid `{(a, b) | Even (a + b)}`
   with `(2, 0) + (0, 2) = 2 • (1, 1)`, and strict omission of the mixed degree-2 factor
   by `PGL₂ × PGL₂`.
4. `SL₃` multiplication (`ex:sl3`, `degrees.tex` L183–207) and Remark `rem:slthree`
   (`orbits.tex` L85–91): `φ(g) = (g E_{31} g⁻¹)_{21} ∈ R_X` of weight `α₁ ∉ Γ`,
   graded cone isomorphism `k[N_{SL₃}] ≃ Diag`, normality, `dim R_{a,a} = (a + 1)³`,
   and `H_{SL₃} = k[N_{SL₃}]²`.
5. Classical and exceptional degree tables (`degrees.tex` L7–68, L114–123,
   `introduction.tex` L134–137, L172–178): `A_{m-1}, C_n, B_n, D_n`, `SL₄` height-12
   weights, `B_{4j+1}` first odd cohomology in degree `2j + 1`, Bourbaki-numbered
   `G₂, F₄, E₆, E₇, E₈`, and the Type `E₇` degree-3 / dimension-56 example with
   adjoint parity exclusion.
6. Type `G₂` vs `A₃` / `SL₄` comparison (`ex:change-type`, `degrees.tex` L258–287):
   concrete reductive `SL₄`, `g₂ ≃ psl₄`, zero center and automatic restrictedness,
   graded cohomology isomorphisms, field degrees `4` vs `2`, unique square-zero lifts,
   and finite free degree-2 nullcone projection `k[N_{SL₄}] = k[N_{G₂}][u]/(u² - c)`.
7. Minuscule dimension theorem (`ex:eseven`, unconditional `dim ∇(ω₇) = dim Ext³ = dim H³ = 56`
   and 56 Weyl translates basis) and Example 10.8 (`ex:spin`, `degrees.tex` L378–464):
   partition cocycles, `SL_{2m}` determinants, `D_{2m}`/`D₄` and `B_n`/`B_{4j+1}` Pfaffians,
   the 45-term `E₇` cubic + 56 Weyl translates, and the Atamanova–Luzgarev `E₈` matching.
8. Explicit `Sp₄` presentation and post-proof bigrading remark (`prop:spfour`,
   `degrees.tex` L466–587): concrete reductive `Sp₄`, `sp₄ ≃ Sym₄`, explicit cocycles
   `v_i, p_{ij}`, Plücker relations, confluent diamond-lemma free basis, orbit/stabilizer
   `(v_*, p_*)`, graded presentation isomorphism over every char-2 field, and
   `Sp₄`-equivariant bigrading identifying bidegree `(a, b)` with `∇(aω₁ + bω₂)`.
-/
namespace CharTwo
open AffineGroup
noncomputable section
set_option autoImplicit false

/-- Combined statement of all concrete manuscript examples, remarks and degree tables. -/
structure ExamplesStatement : Prop where
  sl2_any : ∀ (K : Type) [Field K] [CharP K 2],
    (∃ x y : (SL2.group K).Point K, x * y ≠ y * x) ∧
    (SL2.group K).Reductive ∧
    (SL2.group K).EvaluationAndSymbols (SL2.reductive K).smooth ∧
    (∀ (n : ℕ) (p : SL2.P K), SL2.tate K p ∈ (SL2.group K).F n ↔ p ∈ SL2.O K ^ n) ∧
    (∀ (n : ℕ) (p : SL2.P K), SL2.cohomology K p ∈ (SL2.group K).FirstExtq n ↔ p.IsHomogeneous n) ∧
    (∀ (n : ℕ) (p : SL2.P K), SL2.cup K p ∈ (SL2.group K).Hq n ↔ p.IsHomogeneous n)
  sl2_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    Nonempty ((SL2.group K).SchemePairs 1) ∧ Nonempty (SL2.group K).Flag ∧
    ∀ F : (SL2.group K).Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      F.rank = 1 ∧ d.roots = {SL2.ω d + SL2.ω d} ∧ d.cascade = d.roots ∧ d.D = 2
  pgl2_any : ∀ (K : Type) [Field K] [CharP K 2],
    letI := PGL2.finite_type K
    (∃ x y : (PGL2.group K).Point K, x * y ≠ y * x) ∧
    (PGL2.group K).Reductive ∧
    (∀ n : ℕ, Odd n → (PGL2.group K).FirstExtq n = ⊥) ∧
    squares K (PGL2.N K) < PGL2.invariants K ∧
    (letI := PGL2.fieldExtension K;
      Module.finrank (PGL2.squareField K) (PGL2.imageField K) = 2)
  pgl2_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    letI := PGL2.finite_type K
    Nonempty ((PGL2.group K).SchemePairs 1) ∧ Nonempty (PGL2.group K).Flag ∧
    (∀ F, ∃ J, PGL2.Matched K F J) ∧ (∀ J, ∃ F, PGL2.Matched K F J)
  gl2_any : ∀ (K : Type) [Field K] [CharP K 2],
    letI := GL2.finite_type K
    (∃ x y : (GL2.group K).Point K, x * y ≠ y * x) ∧
    (GL2.group K).Reductive ∧
    (GL2.group K).EvaluationAndSymbols (GL2.reductive K).smooth ∧
    (∀ n : ℕ, Odd n → (GL2.group K).FirstExtq n = ⊥) ∧
    GL2.invariants K = squares K (GL2.N K) ∧
    IsIntegrallyClosed (GL2.N K) ∧
    (GL2.toPGL K).comp (GL2.toSL K) = PGL2.projection K ∧
    (GL2.toPGL K).comp (GL2.isogeny K) = (PGL2.projection K).comp (GL2.prSL K)
  gl2_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    letI := GL2.finite_type K
    (GL2.stdData K).t₀ = 1 ∧ (GL2.stdData K).f = 0 ∧
    ∀ F : (GL2.group K).Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      F.rank = 2 ∧ d.N = 1 ∧ d.r = 1 ∧ d.D = 2 ∧ d.t₀ = 1 ∧ d.f = 0
  cotner : ∀ (K : Type) [Field K] [CharP K 2],
    letI := PGL2.finite_type K
    letI := PGL2.Cotner.involutions_domain K
    letI := PGL2.Cotner.cone_domain K
    (∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] (g : GL (Fin 2) R),
      (PGL2.fromGL K R g) ^ 2 = 1 ↔ g.val.trace = 0) ∧
    Nonempty ((PGL2.group K).Involutions ≃ₐ[K] PGL2.Cotner.ProjComplement K) ∧
    PGL2.Cotner.SmoothAlgebra K (PGL2.group K).Involutions ∧
    Nonempty (ClassGroup (PGL2.group K).Involutions ≃* Multiplicative (ZMod 2)) ∧
    Subsingleton (ClassGroup (PGL2.group K).Cone) ∧
    ¬ Nonempty ((PGL2.group K).Involutions ≃ₐ[K] (PGL2.group K).Cone)
  coupled : ∀ (K : Type) [Field K] [CharP K 2],
    letI := Coupled.finite_type K
    letI := Coupled.finite_type_S2 K
    letI := Coupled.finite_type_Adj K
    (Coupled.group K).Reductive ∧
    (∀ p, Coupled.cupS2 K p ∈ (Coupled.projection K).pullH.range ↔ p ∈ Coupled.Even4 K) ∧
    Module.finrank K ((Coupled.group K).Hq 2) = 10 ∧
    Module.finrank K ((Coupled.Adj K).Hq 2) = 6 ∧
    (Coupled.toAdj K).pullH.range < ⊤ ∧
    Coupled.mixedH K ≠ 0 ∧ Coupled.mixedH K ∈ (Coupled.group K).Hq 2 ∧
      Coupled.mixedH K ∉ (Coupled.toAdj K).pullH.range ∧
    (∀ [IsAlgClosed K],
      AddSubmonoid.closure ({Coupled.ω20 K, Coupled.ω02 K, Coupled.ω11 K} : Set (Coupled.dataG K).Λ) = ⊤ ∧
      Coupled.ω20 K + Coupled.ω02 K = 2 • Coupled.ω11 K ∧
      Coupled.AdjPairs < Coupled.EvenPairs ∧
      Untwist.of K _ (Coupled.mixedH K) ∈
        (Coupled.dataG K).barWeightSpace (Coupled.reductive K) 2 (Coupled.ω11 K).val)
  sl3 : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    (SL3.group K).Reductive ∧
    (SL3.stdData K).t₀ = 1 ∧ (SL3.stdData K).f = 0 ∧
    (SL3.φ K ∈ ((SL3.group K).coneAction (SL3.reductive K).smooth).reducedRight
        (coneEval (SL3.X_lie K) (SL3.X_rsq K)) ∧
      SL3.φ K ≠ 0 ∧ (SL3.stdData K).w₀ SL3.α₁ = -SL3.α₂ ∧ SL3.α₁ ∉ (SL3.stdData K).Γ) ∧
    IsIntegrallyClosed (SL3.group K).Cone ∧
    (SL3.group K).evalH.range = squares K (SL3.group K).Cone ∧
    (∀ a : ℕ, Module.finrank K (SL3.RPiece K a a) = (a + 1) ^ 3) ∧
    (∀ a : ℕ, Module.finrank K ((SL3.stdData K).nabla (a • (SL3.ω₁ + SL3.ω₂))) = (a + 1) ^ 3) ∧
    (∀ a : ℕ, (SL3.group K).Hq (2 * a + 1) = ⊥ ∧ (SL3.group K).FirstExtq (2 * a + 1) = ⊥)
  tables :
    (∀ (m : ℕ), 2 ≤ m → ∀ (i : Fin (m - 1)),
      (DegreeTable.typeA (m - 1)).fundDegree i = (min (i.val + 1) (m - 1 - i.val) : ℤ) ∧
      ((DegreeTable.typeA (m - 1)).opp i).val = m - 2 - i.val) ∧
    (∀ (n : ℕ) (i : Fin n),
      (DegreeTable.typeC n).fundDegree i = (i.val + 1 : ℤ) ∧
      (DegreeTable.typeC n).opp i = i) ∧
    (∀ (n : ℕ) (i : Fin n),
      (DegreeTable.typeB n).fundDegree i =
        (if i.val + 1 < n then (2 * (i.val / 2 + 1) : ℤ) else ((n + 1) / 2 : ℤ)) ∧
      (DegreeTable.typeB n).opp i = i) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (i : Fin n),
      (DegreeTable.typeD n hn).fundDegree i =
        if i.val + 2 < n then (2 * (i.val / 2 + 1) : ℤ) else (n / 2 : ℤ)) ∧
    (DegreeTable.typeG2.N = 6 ∧ ∀ i : Fin 2, DegreeTable.typeG2.fundDegree i = ![2, 2] i) ∧
    (DegreeTable.typeF4.N = 24 ∧ ∀ i : Fin 4, DegreeTable.typeF4.fundDegree i = ![2, 6, 4, 2] i) ∧
    (DegreeTable.typeE6.N = 36 ∧ ∀ i : Fin 6, DegreeTable.typeE6.fundDegree i = ![2, 2, 4, 6, 4, 2] i) ∧
    (DegreeTable.typeE7.N = 63 ∧ ∀ i : Fin 7, DegreeTable.typeE7.fundDegree i = ![2, 5, 6, 8, 7, 4, 3] i) ∧
    (DegreeTable.typeE8.N = 120 ∧ ∀ i : Fin 8, DegreeTable.typeE8.fundDegree i = ![4, 8, 10, 14, 12, 8, 6, 2] i) ∧
    ((∏ α ∈ DegreeTable.typeE7.posRoots,
      (((DegreeTable.coordSum (DegreeTable.typeE7.coroot α) +
          (DegreeTable.typeE7.coroot α) 6 : ℤ) : ℚ) /
        ((DegreeTable.coordSum (DegreeTable.typeE7.coroot α) : ℤ) : ℚ))) = 56)
  sl4_group : ∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (_red : G.Reductive) (F : G.Flag) (d : F.Data)
    (ht : DegreeTable.HasType d (DegreeTable.typeA 3)) (sc : DegreeTable.SimplyConnected ht)
    (x : d.Λ),
    d.height x.val = 12 ↔
      (x.val = (2 : ℤ) • sc.omega 0 + (2 : ℤ) • sc.omega 2 ∧ d.degree x.val = 4) ∨
      (x.val = (3 : ℤ) • sc.omega 1 ∧ d.degree x.val = 6)
  b4j1_group : ∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (_red : G.Reductive) (F : G.Flag) (d : F.Data)
    (j : ℕ) (_hj : 1 ≤ j)
    (ht : DegreeTable.HasType d (DegreeTable.typeB (4 * j + 1)))
    (_sc : DegreeTable.SimplyConnected ht),
    (∀ q : ℕ, Odd q → q < 2 * j + 1 → G.FirstExtq q = ⊥ ∧ G.Hq q = ⊥) ∧
    (G.FirstExtq (2 * j + 1) ≠ ⊥ ∧ G.Hq (2 * j + 1) ≠ ⊥)
  e7_group : ∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (_red : G.Reductive) (F : G.Flag) (d : F.Data)
    (ht : DegreeTable.HasType d DegreeTable.typeE7),
    (∀ (sc : DegreeTable.SimplyConnected ht),
      (G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥) ∧
      (G.FirstExtq 3 ≠ ⊥ ∧ G.Hq 3 ≠ ⊥) ∧
      Nonempty (↥(Untwist.sub (G.FirstExtq 3)) ≃ₗ[K] ↥(d.nabla (sc.omega 6)))) ∧
    (DegreeTable.IsAdjoint d →
      (∀ q : ℕ, Odd q → G.Hq q = ⊥ ∧ G.FirstExtq q = ⊥) ∧
      G.Hq 3 = ⊥ ∧ G.FirstExtq 3 = ⊥)
  sp4_any : ∀ (K : Type) [Field K] [CharP K 2],
    (∃ x y : (Sp4.group K).Point K, x * y ≠ y * x) ∧
    (Sp4.group K).Reductive ∧
    (Sp4.group K).EvaluationAndSymbols (Sp4.reductive K).smooth ∧
    Module.finrank K (Sp4.group K).lie = 10 ∧
    (∀ x : (Sp4.group K).lie,
      (Sp4.lieSymEquiv K ((Sp4.group K).rsq x)).val =
        (Sp4.lieSymEquiv K x).val * Sp4.J K * (Sp4.lieSymEquiv K x).val) ∧
    (∀ i j : Fin 4,
      (Sp4.group K).polyD.d (Sp4.Z K i j) = ∑ k : Fin 4, Sp4.Z K i k * Sp4.Z K (Sp4.swap k) j) ∧
    (∀ i : Fin 4, (Sp4.group K).polyD.d (Sp4.Z K i i) = 0) ∧
    (Sp4.pCls K 0 1 = Sp4.pCls K 2 3 ∧
     Sp4.vCls K 0 * Sp4.pCls K 1 2 + Sp4.vCls K 1 * Sp4.pCls K 0 2 + Sp4.vCls K 2 * Sp4.pCls K 0 1 = 0 ∧
     Sp4.vCls K 0 * Sp4.pCls K 1 3 + Sp4.vCls K 1 * Sp4.pCls K 0 3 + Sp4.vCls K 3 * Sp4.pCls K 0 1 = 0 ∧
     Sp4.vCls K 0 * Sp4.pCls K 2 3 + Sp4.vCls K 2 * Sp4.pCls K 0 3 + Sp4.vCls K 3 * Sp4.pCls K 0 2 = 0 ∧
     Sp4.vCls K 1 * Sp4.pCls K 2 3 + Sp4.vCls K 2 * Sp4.pCls K 1 3 + Sp4.vCls K 3 * Sp4.pCls K 1 2 = 0 ∧
     Sp4.pCls K 0 1 * Sp4.pCls K 2 3 + Sp4.pCls K 0 2 * Sp4.pCls K 1 3 + Sp4.pCls K 0 3 * Sp4.pCls K 1 2 = 0) ∧
    (∀ x : Localization.Away (Sp4.f01 K * Sp4.f42 K),
      (∃ (a₁ : Sp4.B' K) (m : ℕ), x * algebraMap (Sp4.B' K) _ (Sp4.f01 K ^ m) = algebraMap (Sp4.B' K) _ a₁) →
      (∃ (a₂ : Sp4.B' K) (k : ℕ), x * algebraMap (Sp4.B' K) _ (Sp4.f42 K ^ k) = algebraMap (Sp4.B' K) _ a₂) →
      ∃ b : Sp4.B' K, x = algebraMap (Sp4.B' K) _ b) ∧
    (∀ i : Fin 4, Sp4.presentationH K (Sp4.vB K i) = Sp4.vH K i) ∧
    (∀ i j : Fin 4, Sp4.presentationH K (Sp4.pB K i j) = Sp4.pH K i j) ∧
    (∀ i : Fin 4, Sp4.presentationExt K (Sp4.vB K i) = Sp4.vExt K i) ∧
    (∀ i j : Fin 4, Sp4.presentationExt K (Sp4.pB K i j) = Sp4.pExt K i j) ∧
    (∀ q x, x ∈ Sp4.degPiece K q ↔ Sp4.presentationH K x ∈ (Sp4.group K).Hq q) ∧
    (∀ q x, x ∈ Sp4.degPiece K q ↔ Sp4.presentationExt K x ∈ (Sp4.group K).FirstExtq q) ∧
    (Module.finrank K ((Sp4.group K).Hq 1) = 4 ∧
     Module.finrank K ((Sp4.group K).FirstExtq 1) = 4 ∧
     Module.finrank K ((Sp4.group K).Hq 2) = 15 ∧
     Module.finrank K ((Sp4.group K).FirstExtq 2) = 15)
  sp4_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    (Sp4.group K).Reductive ∧
    (Sp4.stdData K).roots = {Sp4.α₁, Sp4.α₂, Sp4.α₁₂, Sp4.α₂₁} ∧
    (Sp4.stdData K).cascade = {Sp4.α₂₁, Sp4.α₂} ∧
    (Sp4.stdData K).N = 4 ∧
    (Sp4.stdData K).r = 2 ∧
    (Sp4.stdData K).D = 6 ∧
    (Sp4.stdData K).η = ![1, 1] ∧
    (Sp4.stdData K).twiceRho = ![3, 1] ∧
    (∀ a b : ℕ, (Sp4.oppData K).degree (a • Sp4.ω₁ + b • Sp4.ω₂) = (a : ℤ) + 2 * (b : ℤ)) ∧
    (∀ a b : ℕ, (Sp4.oppData K).height (a • Sp4.ω₁ + b • Sp4.ω₂) = 3 * (a : ℤ) + 4 * (b : ℤ)) ∧
    (∀ g : (Sp4.group K).Point K, g ∈ (Sp4.oppFlag K).minus ↔ Sp4.StabilizesFlag K (Sp4.points K K g)) ∧
    (∀ g : (Sp4.group K).Point K,
      g ∈ ((Sp4.group K).coneAction (Sp4.reductive K).smooth).stabilizer
          (coneEval (Sp4.X_lie K) (Sp4.X_rsq K)) ↔
        Sp4.FixesPair K (Sp4.points K K g)) ∧
    ((((Sp4.group K).coneAction (Sp4.reductive K).smooth).stabilizer
        (coneEval (Sp4.X_lie K) (Sp4.X_rsq K)) : Set ((Sp4.group K).Point K)) =
      (Sp4.oppFlag K).Uminus) ∧
    (∀ b : Sp4.B' K,
      ((Sp4.group K).coneAction (Sp4.reductive K).smooth).pullOrbit
          (coneEval (Sp4.X_lie K) (Sp4.X_rsq K)) ((Sp4.group K).evalHFirst (Sp4.reductive K).smooth)
          (Untwist.val (Sp4.presentationUntwistH K b)) =
        (Sp4.orbMap K b) ^ 2) ∧
    (∀ b : Sp4.B' K,
      ((Sp4.group K).coneAction (Sp4.reductive K).smooth).orbitRoot
          (coneEval (Sp4.X_lie K) (Sp4.X_rsq K)) ((Sp4.group K).evalHFirst (Sp4.reductive K).smooth)
          (Sp4.reductive K).smooth (Sp4.presentationUntwistH K b) =
        Sp4.orbMap K b) ∧
    (∀ i : Fin 4, Sp4.presentationH K (Sp4.vB K i) = Sp4.vH K i ∧ Sp4.presentationExt K (Sp4.vB K i) = Sp4.vExt K i) ∧
    (∀ i j : Fin 4, Sp4.presentationH K (Sp4.pB K i j) = Sp4.pH K i j ∧ Sp4.presentationExt K (Sp4.pB K i j) = Sp4.pExt K i j) ∧
    (∀ q x, x ∈ Sp4.degPiece K q ↔ Sp4.presentationH K x ∈ (Sp4.group K).Hq q) ∧
    (∀ q x, x ∈ Sp4.degPiece K q ↔ Sp4.presentationExt K x ∈ (Sp4.group K).FirstExtq q) ∧
    (∀ g t i, (g * (Sp4.oppFlag K).T.τ t).eval (Sp4.orbV K i) = (Lattice.character (-Sp4.ω₁) t : K) * g.eval (Sp4.orbV K i)) ∧
    (∀ g t i j, (g * (Sp4.oppFlag K).T.τ t).eval (Sp4.orbP K i j) = (Lattice.character (-Sp4.ω₂) t : K) * g.eval (Sp4.orbP K i j)) ∧
    (∀ (a b : ℕ) (g : (Sp4.group K).Point K) (u : Sp4.untwistBidegPiece K a b),
      ∃ hu : ((Sp4.group K).cupUntwist (Sp4.reductive K).smooth).act g u.val ∈ Sp4.untwistBidegPiece K a b,
        Sp4.untwistBidegEquivNabla K a b ⟨((Sp4.group K).cupUntwist (Sp4.reductive K).smooth).act g u.val, hu⟩ =
          inducedAct (Sp4.oppData K).weights (a • Sp4.ω₁ + b • Sp4.ω₂) g (Sp4.untwistBidegEquivNabla K a b u)) ∧
    (Untwist.sub ((Sp4.group K).Hq 2) = Sp4.untwistBidegPiece K 2 0 ⊔ Sp4.untwistBidegPiece K 0 1 ∧
     Disjoint (Sp4.untwistBidegPiece K 2 0) (Sp4.untwistBidegPiece K 0 1) ∧
     (Sp4.oppData K).height (2 • Sp4.ω₁) = 6 ∧
     Module.finrank K ((Sp4.oppData K).nabla (2 • Sp4.ω₁)) = 10 ∧
     Sp4.untwistBidegPiece K 2 0 =
       Submodule.span K
         {u : Untwist K (Sp4.group K).H |
           ∃ i j : Fin 4, u = Untwist.of K (Sp4.group K).H (Sp4.vH K i * Sp4.vH K j)} ∧
     (Sp4.oppData K).height Sp4.ω₂ = 4 ∧
     Module.finrank K ((Sp4.oppData K).nabla Sp4.ω₂) = 5 ∧
     Sp4.untwistBidegPiece K 0 1 =
       Submodule.span K
         {Untwist.of K (Sp4.group K).H (Sp4.pH K 0 1), Untwist.of K (Sp4.group K).H (Sp4.pH K 0 2),
          Untwist.of K (Sp4.group K).H (Sp4.pH K 0 3), Untwist.of K (Sp4.group K).H (Sp4.pH K 1 2),
          Untwist.of K (Sp4.group K).H (Sp4.pH K 1 3)} ∧
     Module.finrank K ((Sp4.group K).Hq 2) = 15 ∧
     Module.finrank K ((Sp4.group K).FirstExtq 2) = 15)
  g2_sl4_any : ∀ (K : Type) [Field K] [CharP K 2], G2SL4.ExampleChangeTypeAnyField K
  g2_sl4_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], G2SL4.ExampleChangeType K
  spin_cocycles : ∀ (K : Type) [Field K] [CharP K 2],
    (∀ {n : ℕ} (R : DegreeTable.CartanSystem n) (w : Fin n → ℤ),
      Spin.IsSimplyLaced R → Spin.IsSelfDualMinuscule R w →
        R.B (Spin.twoLamVec R w) (Spin.twoLamVec R w) = 2 * (Spin.cascadeSupport R w).card ∧
        (∀ M : Multiset ↥R.posRoots, M.card = (Spin.cascadeSupport R w).card →
          (M.map Subtype.val).sum = Spin.twoLamVec R w →
          (∀ β ∈ M, Spin.wtPair w β.val = 1) ∧ M.Nodup ∧
          (∀ β ∈ M, ∀ γ ∈ M, β ≠ γ → R.B β.val γ.val = 0)) ∧
        Spin.chevDer R K (Spin.partPoly R K (Spin.minPartSet R w)) = 0 ∧
        Spin.borelDer R K (Spin.partPolyBorel R K (Spin.minPartSet R w)) = 0 ∧
        (∀ (α : ↥R.posRoots) (t : K),
          Spin.posRootAction R K α t (Spin.partPolyQB R K (Spin.minPartSet R w)) =
            Spin.partPolyQB R K (Spin.minPartSet R w)) ∧
        Spin.cascadeEval R K (Spin.partPoly R K (Spin.minPartSet R w)) = 1) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m),
      (Spin.minPartSet (DegreeTable.typeA (2 * m - 1)) (Spin.midWeightA m hm)).card = Nat.factorial m ∧
      Spin.partPoly (DegreeTable.typeA (2 * m - 1)) K
          (Spin.minPartSet (DegreeTable.typeA (2 * m - 1)) (Spin.midWeightA m hm)) =
        Matrix.det (Spin.lowerLeftMatrix K m hm) ∧
      Spin.chevDer (DegreeTable.typeA (2 * m - 1)) K (Matrix.det (Spin.lowerLeftMatrix K m hm)) = 0 ∧
      Spin.borelDer (DegreeTable.typeA (2 * m - 1)) K (Matrix.det (Spin.lowerLeftMatrixBorel K m hm)) = 0 ∧
      (∀ (α : ↥(DegreeTable.typeA (2 * m - 1)).posRoots) (t : K),
        Spin.posRootAction (DegreeTable.typeA (2 * m - 1)) K α t (Matrix.det (Spin.lowerLeftMatrixQB K m hm)) =
          Matrix.det (Spin.lowerLeftMatrixQB K m hm)) ∧
      Spin.cascadeEval (DegreeTable.typeA (2 * m - 1)) K (Matrix.det (Spin.lowerLeftMatrix K m hm)) = 1) ∧
    ((∀ (m : ℕ) (hm : 2 ≤ m),
      (Spin.minPartSet (DegreeTable.typeD (2 * m) (by omega)) (Spin.spinWeightD m hm)).card =
        Spin.doubleFactorial (2 * m - 1) ∧
      Spin.partPoly (DegreeTable.typeD (2 * m) (by omega)) K
          (Spin.minPartSet (DegreeTable.typeD (2 * m) (by omega)) (Spin.spinWeightD m hm)) =
        Spin.pfaffian (Spin.pfaffianMatrixD K m hm) ∧
      Spin.chevDer (DegreeTable.typeD (2 * m) (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K m hm)) = 0 ∧
      Spin.borelDer (DegreeTable.typeD (2 * m) (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixDBorel K m hm)) = 0 ∧
      (∀ (α : ↥(DegreeTable.typeD (2 * m) (by omega)).posRoots) (t : K),
        Spin.posRootAction (DegreeTable.typeD (2 * m) (by omega)) K α t (Spin.pfaffian (Spin.pfaffianMatrixDQB K m hm)) =
          Spin.pfaffian (Spin.pfaffianMatrixDQB K m hm)) ∧
      Spin.cascadeEval (DegreeTable.typeD (2 * m) (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K m hm)) = 1) ∧
     ((Spin.minPartSet (DegreeTable.typeD 4 (by omega)) (Spin.spinWeightD 2 le_rfl)).card = 3 ∧
      (Spin.cascadeSupport (DegreeTable.typeD 4 (by omega)) (Spin.spinWeightD 2 le_rfl)).card = 2 ∧
      Spin.chevDer (DegreeTable.typeD 4 (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K 2 le_rfl)) = 0 ∧
      Spin.borelDer (DegreeTable.typeD 4 (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixDBorel K 2 le_rfl)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeD 4 (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K 2 le_rfl)) = 1)) ∧
    ((∀ (n : ℕ) (hn : 3 ≤ n),
      (Spin.minPartSet (DegreeTable.typeB n) (Spin.spinWeightB n hn)).card =
        Spin.doubleFactorial (2 * Spin.halfB n - 1) ∧
      Spin.partPoly (DegreeTable.typeB n) K (Spin.minPartSet (DegreeTable.typeB n) (Spin.spinWeightB n hn)) =
        Spin.pfaffian (Spin.pfaffianMatrixB K n) ∧
      Spin.chevDer (DegreeTable.typeB n) K (Spin.pfaffian (Spin.pfaffianMatrixB K n)) = 0 ∧
      Spin.borelDer (DegreeTable.typeB n) K (Spin.pfaffian (Spin.pfaffianMatrixBBorel K n)) = 0 ∧
      (∀ (α : ↥(DegreeTable.typeB n).posRoots) (t : K),
        Spin.posRootAction (DegreeTable.typeB n) K α t (Spin.pfaffian (Spin.pfaffianMatrixBQB K n)) =
          Spin.pfaffian (Spin.pfaffianMatrixBQB K n)) ∧
      Spin.cascadeEval (DegreeTable.typeB n) K (Spin.pfaffian (Spin.pfaffianMatrixB K n)) = 1) ∧
     (∀ (j : ℕ) (hj : 1 ≤ j),
      Spin.halfB (4 * j + 1) = 2 * j + 1 ∧
      (Spin.minPartSet (DegreeTable.typeB (4 * j + 1)) (Spin.spinWeightB (4 * j + 1) (by omega))).card =
        Spin.doubleFactorial (4 * j + 1) ∧
      Spin.chevDer (DegreeTable.typeB (4 * j + 1)) K (Spin.pfaffian (Spin.pfaffianMatrixB K (4 * j + 1))) = 0 ∧
      Spin.borelDer (DegreeTable.typeB (4 * j + 1)) K (Spin.pfaffian (Spin.pfaffianMatrixBBorel K (4 * j + 1))) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeB (4 * j + 1)) K (Spin.pfaffian (Spin.pfaffianMatrixB K (4 * j + 1))) = 1) ∧
     ((Spin.minPartSet (DegreeTable.typeB 3) (Spin.spinWeightB 3 le_rfl)).card = 3 ∧
      Spin.chevDer (DegreeTable.typeB 3) K (Spin.pfaffian (Spin.pfaffianMatrixB K 3)) = 0 ∧
      Spin.borelDer (DegreeTable.typeB 3) K (Spin.pfaffian (Spin.pfaffianMatrixBBorel K 3)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeB 3) K (Spin.pfaffian (Spin.pfaffianMatrixB K 3)) = 1) ∧
     ((Spin.minPartSet (DegreeTable.typeB 4) (Spin.spinWeightB 4 (by omega))).card = 3 ∧
      Spin.chevDer (DegreeTable.typeB 4) K (Spin.pfaffian (Spin.pfaffianMatrixB K 4)) = 0 ∧
      Spin.borelDer (DegreeTable.typeB 4) K (Spin.pfaffian (Spin.pfaffianMatrixBBorel K 4)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeB 4) K (Spin.pfaffian (Spin.pfaffianMatrixB K 4)) = 1)) ∧
    (((Spin.minPartSet DegreeTable.typeE7 (DegreeTable.unitVec 6)).card = 45 ∧
      (∀ S ∈ Spin.minPartSet DegreeTable.typeE7 (DegreeTable.unitVec 6), ∀ β ∈ S, β.val 6 = 1) ∧
      (∀ β : ↥DegreeTable.typeE7.posRoots, β.val 6 = 1 →
        ((Spin.minPartSet DegreeTable.typeE7 (DegreeTable.unitVec 6)).filter (fun S => β ∈ S)).card = 5)) ∧
     ((Finset.univ.filter (fun β : ↥DegreeTable.typeE7.posRoots =>
        DegreeTable.typeE7.B β.val (DegreeTable.ofList 7 [2, 2, 3, 4, 3, 2, 1]) = 0)).card = 30 ∧
      ((Finset.powersetCard 2 (Finset.univ.filter (fun β : ↥DegreeTable.typeE7.posRoots =>
        DegreeTable.typeE7.B β.val (DegreeTable.ofList 7 [2, 2, 3, 4, 3, 2, 1]) = 0))).filter
        (fun p => (∑ β ∈ p, β.val) =
          Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6) -
            DegreeTable.ofList 7 [2, 2, 3, 4, 3, 2, 1])).card = 5) ∧
     (Spin.chevDer DegreeTable.typeE7 K (Spin.e7Cubic K) = 0 ∧
      Spin.borelDer DegreeTable.typeE7 K (Spin.e7CubicBorel K) = 0 ∧
      (∀ (α : ↥DegreeTable.typeE7.posRoots) (t : K),
        Spin.posRootAction DegreeTable.typeE7 K α t (Spin.e7CubicQB K) = Spin.e7CubicQB K) ∧
      Spin.cascadeEval DegreeTable.typeE7 K (Spin.e7Cubic K) = 1) ∧
     (∀ idx : Fin 56,
      let w := Spin.weylWordEquiv DegreeTable.typeE7 (Spin.e7BFSWord 60 idx.val)
      let v : Fin 7 → ℤ := w (Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6))
      (Spin.signedTriplesE7 v).card = 45 ∧
      Spin.chevDer DegreeTable.typeE7 K (Spin.signedPartPoly DegreeTable.typeE7 K (Spin.signedTriplesE7 (-v))) = 0) ∧
     ((DegreeTable.typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 ∧
      Spin.alTarget (DegreeTable.unitVec 7) = -Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6) ∧
      Spin.signedTriplesE7 (Spin.alTarget (DegreeTable.unitVec 7)) =
        (Spin.minPartSet DegreeTable.typeE7 (DegreeTable.unitVec 6)).image (Finset.image (fun β => (false, β))) ∧
      (∃ e : ↥(DegreeTable.typeE8.posRoots.filter (fun δ => δ 7 = 1)) ≃ Fin 56,
        ∀ δ : ↥(DegreeTable.typeE8.posRoots.filter (fun δ => δ 7 = 1)),
          let v := Spin.weylWordEquiv DegreeTable.typeE7 (Spin.e7BFSWord 60 (e δ).val)
            (Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6))
          ((2 : ℤ) • δ.val - DegreeTable.ofList 8 Spin.e8ThetaL) 7 = 0 ∧
          Spin.alTarget δ.val = -v ∧
          (Spin.signedTriplesE7 (Spin.alTarget δ.val)).card = 45)))
  spin_closed : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
    (∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      {G : AffineGroup K A} (_red : G.Reductive) {F : G.Flag} (d : F.Data)
      {lam : F.P}, Spin.IsMinuscule d lam → d.nabla lam ≠ ⊥ →
        Module.Finite K ↥(d.nabla lam) ∧
        (∀ μ ∈ Spin.weylOrbit d lam, Module.finrank K ↥(Spin.weightSpace d lam μ) = 1) ∧
        Module.finrank K ↥(d.nabla lam) = (Spin.weylOrbit d lam).card) ∧
    (∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}
      {ht : DegreeTable.HasType d DegreeTable.typeE7} (sc : DegreeTable.SimplyConnected ht),
        (G.FirstExtq 1 = ⊥ ∧ G.Hq 1 = ⊥) ∧
        Module.finrank K ↥(d.nabla (sc.omega 6)) = 56 ∧
        Module.finrank K ↥(G.FirstExtq 3) = 56 ∧
        Module.finrank K ↥(G.Hq 3) = 56 ∧
        (∃ v₀ : ↥(G.FirstExtq 3), v₀ ≠ 0 ∧
          ∀ t : TorusPoints K F.rank,
            G.extAction.act (F.T.τ t) v₀.val = (Lattice.character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) ∧
        (∀ (v₀ : ↥(G.FirstExtq 3)), v₀ ≠ 0 →
          (∀ t : TorusPoints K F.rank,
            G.extAction.act (F.T.τ t) v₀.val = (Lattice.character ((2 : ℤ) • sc.omega 6) t : K) • v₀.val) →
          ∀ (rep : ↥(Spin.weylOrbit d (sc.omega 6)) → G.Point K),
            (∀ μ, ∃ w ∈ d.reflections, F.Implements (rep μ) w ∧ w (sc.omega 6) = μ.val) →
            ∃ b : Module.Basis ↥(Spin.weylOrbit d (sc.omega 6)) K ↥(G.FirstExtq 3),
              ∀ μ, b μ = Spin.e7Ext3Action red (rep μ) v₀)) ∧
    ((∀ (m : ℕ) (hm : 1 ≤ m),
      (Spin.minPartSet (DegreeTable.typeA (2 * m - 1)) (Spin.midWeightA m hm)).card = Nat.factorial m ∧
      Spin.partPoly (DegreeTable.typeA (2 * m - 1)) K
          (Spin.minPartSet (DegreeTable.typeA (2 * m - 1)) (Spin.midWeightA m hm)) =
        Matrix.det (Spin.lowerLeftMatrix K m hm) ∧
      Spin.chevDer (DegreeTable.typeA (2 * m - 1)) K (Matrix.det (Spin.lowerLeftMatrix K m hm)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeA (2 * m - 1)) K (Matrix.det (Spin.lowerLeftMatrix K m hm)) = 1) ∧
     (∀ (m : ℕ) (hm : 2 ≤ m),
      (Spin.minPartSet (DegreeTable.typeD (2 * m) (by omega)) (Spin.spinWeightD m hm)).card =
        Spin.doubleFactorial (2 * m - 1) ∧
      Spin.partPoly (DegreeTable.typeD (2 * m) (by omega)) K
          (Spin.minPartSet (DegreeTable.typeD (2 * m) (by omega)) (Spin.spinWeightD m hm)) =
        Spin.pfaffian (Spin.pfaffianMatrixD K m hm) ∧
      Spin.chevDer (DegreeTable.typeD (2 * m) (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K m hm)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeD (2 * m) (by omega)) K (Spin.pfaffian (Spin.pfaffianMatrixD K m hm)) = 1) ∧
     (∀ (n : ℕ) (hn : 3 ≤ n),
      (Spin.minPartSet (DegreeTable.typeB n) (Spin.spinWeightB n hn)).card =
        Spin.doubleFactorial (2 * Spin.halfB n - 1) ∧
      Spin.partPoly (DegreeTable.typeB n) K (Spin.minPartSet (DegreeTable.typeB n) (Spin.spinWeightB n hn)) =
        Spin.pfaffian (Spin.pfaffianMatrixB K n) ∧
      Spin.chevDer (DegreeTable.typeB n) K (Spin.pfaffian (Spin.pfaffianMatrixB K n)) = 0 ∧
      Spin.cascadeEval (DegreeTable.typeB n) K (Spin.pfaffian (Spin.pfaffianMatrixB K n)) = 1) ∧
     ((Spin.minPartSet DegreeTable.typeE7 (DegreeTable.unitVec 6)).card = 45 ∧
      Spin.chevDer DegreeTable.typeE7 K (Spin.e7Cubic K) = 0 ∧
      Spin.cascadeEval DegreeTable.typeE7 K (Spin.e7Cubic K) = 1 ∧
      (∀ idx : Fin 56,
        let v := Spin.weylWordEquiv DegreeTable.typeE7 (Spin.e7BFSWord 60 idx.val)
          (Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6))
        (Spin.signedTriplesE7 v).card = 45 ∧
        Spin.chevDer DegreeTable.typeE7 K (Spin.signedPartPoly DegreeTable.typeE7 K (Spin.signedTriplesE7 (-v))) = 0) ∧
      (DegreeTable.typeE8.posRoots.filter (fun δ => δ 7 = 1)).card = 56 ∧
      Spin.alTarget (DegreeTable.unitVec 7) = -Spin.twoLamVec DegreeTable.typeE7 (DegreeTable.unitVec 6)))

/-- Verified manuscript examples, counterexamples, and classical/exceptional degree tables. -/
theorem examples : ExamplesStatement where
  sl2_any K _ _ :=
    ⟨SL2.noncommutative K, SL2.reductive K, SL2.theoremA K,
      SL2.tate_order K, SL2.cohomology_degree K, SL2.cup_degree K⟩
  sl2_closed K _ _ _ :=
    ⟨(SL2.scheme_pairs_iff K 1).mpr rfl, (SL2.theoremB K).1, fun F =>
      ⟨((SL2.theoremB K).2 F).1, fun d =>
        ⟨(SL2.rank d).1, SL2.roots d, SL2.cascade_all d, SL2.D_eq d⟩⟩⟩
  pgl2_any K _ _ := by
    let := PGL2.finite_type K
    exact ⟨PGL2.noncommutative K, PGL2.reductive K, fun _ => PGL2.no_odd K,
      PGL2.squares_strict K, PGL2.field_degree_two K⟩
  pgl2_closed K _ _ _ := by
    let := PGL2.finite_type K
    exact ⟨(PGL2.scheme_pairs_iff K 1).mpr rfl, (PGL2.theoremB K).1,
      PGL2.match_SL K, PGL2.match_PGL K⟩
  gl2_any K _ _ := by
    let := GL2.finite_type K
    exact ⟨GL2.noncommutative K, GL2.reductive K, GL2.theoremA K,
      fun _ => GL2.no_odd K, GL2.invariants_eq_squares K, GL2.cone_normal K,
      GL2.toPGL_comp_toSL K, GL2.toPGL_comp_isogeny K⟩
  gl2_closed K _ _ _ := by
    let := GL2.finite_type K
    exact ⟨(GL2.stdData_orbit_invariants K).1, (GL2.stdData_orbit_invariants K).2, fun F =>
      ⟨((GL2.theoremB K).2 F).1, fun d =>
        ⟨(GL2.rank d).1, (GL2.rank d).2, GL2.r_eq d, GL2.D_eq d,
          GL2.t0_eq_one d, GL2.f_eq_zero d⟩⟩⟩
  cotner K _ _ := by
    let := PGL2.finite_type K
    let := PGL2.Cotner.involutions_domain K
    let := PGL2.Cotner.cone_domain K
    exact ⟨fun _ _ _ _ g => PGL2.Cotner.fromGL_involution_iff K g,
      ⟨PGL2.Cotner.involutionProjEquiv K⟩, PGL2.Cotner.involutions_smooth K,
      ⟨PGL2.Cotner.involutions_classGroup_equiv K⟩,
      PGL2.Cotner.cone_classGroup_subsingleton K,
      PGL2.Cotner.involutions_not_iso_cone K⟩
  coupled K _ _ := by
    let := Coupled.finite_type K
    let := Coupled.finite_type_S2 K
    let := Coupled.finite_type_Adj K
    exact ⟨Coupled.reductive K, Coupled.pullH_range K,
      Coupled.finrank_Hq_two K, Coupled.finrank_Adj_Hq_two K,
      Coupled.toAdj_pullH_range_lt K, Coupled.mixedH_ne_zero K,
      Coupled.mixedH_deg_two K, Coupled.mixedH_not_mem_toAdj_range K,
      fun [_] => ⟨Coupled.Λ_generators K, Coupled.Λ_relation K,
        Coupled.AdjPairs_lt_EvenPairs, Coupled.mixedH_weight K⟩⟩
  sl3 K _ _ _ :=
    ⟨SL3.reductive K, SL3.stdData_t₀ K, SL3.stdData_f K,
      ⟨(SL3.remark_slthree K).1, (SL3.remark_slthree K).2.1,
        (SL3.remark_slthree K).2.2.2.1, (SL3.remark_slthree K).2.2.2.2⟩,
      SL3.cone_normal K, SL3.evalH_range_eq_squares K,
      SL3.finrank_RPiece K, SL3.finrank_nabla K, SL3.odd_cohomology_vanish K⟩
  tables :=
    ⟨DegreeTable.classicalDegreeTables.1,
      fun n i => ⟨DegreeTable.typeC_fundDegree n i, DegreeTable.typeC_opp n i⟩,
      fun n i => ⟨DegreeTable.typeB_fundDegree n i, DegreeTable.typeB_opp n i⟩,
      fun n hn i => DegreeTable.typeD_fundDegree n hn i,
      ⟨DegreeTable.typeG2_N, DegreeTable.typeG2_fundDegree⟩,
      ⟨DegreeTable.typeF4_N, DegreeTable.typeF4_fundDegree⟩,
      ⟨DegreeTable.typeE6_N, DegreeTable.typeE6_fundDegree⟩,
      ⟨DegreeTable.typeE7_N, DegreeTable.typeE7_fundDegree⟩,
      ⟨DegreeTable.typeE8_N, DegreeTable.typeE8_fundDegree⟩,
      DegreeTable.e7_weyl_dim_product.2⟩
  sl4_group _ _ _ _ _ _ _ _ _ red _ _ ht sc x :=
    DegreeTable.sl4_group_height_twelve red ht sc x
  b4j1_group _ _ _ _ _ _ _ _ _ red _ _ j hj ht sc := by
    obtain ⟨h1, h2, _⟩ := DegreeTable.typeB_4j1_first_odd_cohomology red j hj ht sc
    exact ⟨h1, h2⟩
  e7_group _ _ _ _ _ _ _ _ _ red _ _ ht := by
    refine ⟨fun sc => ?_, (DegreeTable.e7_adjoint_parity_exclusion red ht).2.2.2.1⟩
    obtain ⟨h1, h3, ⟨φ, _⟩, _⟩ := DegreeTable.e7_simply_connected_example red ht sc
    exact ⟨h1, h3, ⟨φ⟩⟩
  sp4_any K _ _ := Sp4.propositionSp4_anyField K
  sp4_closed K _ _ _ := Sp4.propositionSp4 K
  g2_sl4_any K _ _ := G2SL4.exampleChangeType_anyField K
  g2_sl4_closed K _ _ _ := G2SL4.exampleChangeType K
  spin_cocycles K _ _ := Spin.exampleSpin_cocycles K
  spin_closed K _ _ _ := Spin.exampleSpin K

end
end CharTwo
#print axioms CharTwo.examples
