import CharTwo.FamilyFieldsCorollary
import CharTwo.FamilyFieldsHeightGraded

/-!
# Strengthened Section 11 (`thm:relative`, `cor:strong`, arbitrary fields, and `gr_W R^{(-1)}`)

This umbrella module bundles every strengthened assertion of Section 11 (`family.tex`)
into `CharTwo.FamilyFieldsStatement` / `CharTwo.familyFieldsTheorem`:

1. **Theorem 11.1 (`thm:relative`) over EVERY characteristic-two field `K`:**
   * Natural scalar extension `L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees`
     commuting with `Polynomial K → Polynomial L`.
   * Relative theorem `red.RelativeAt` over every char-2 field `K`.
   * The total ring `G.tateRees` (and `G.relativeComplex.H`) is a finitely generated
     normal Gorenstein domain (`NormalGorensteinDomain`, global and local at every prime).
   * Every scheme fiber `Family.fiberAt G.tateRees P` (`P : PrimeSpectrum (Polynomial K)`)
     is a finitely generated normal Gorenstein domain over its residue field `κ(P)`,
     isomorphic to `G.FirstExt ≃ G.H` when `X ∈ P` and to `(G.extendField κ(P)).T`
     when `X ∉ P` (covering all nonzero closed primes and the generic point `(0)`).

2. **Corollary 11.2 (`cor:strong`) splitting condition over EVERY char-2 field `K`:**
   * Equivalence of `SplittingDomain R` ("very strong `F`-regularity") with
     `StronglyFRegular R` for `F`-finite characteristic-two rings.
   * Explicit splitting descent along arbitrary field extensions `L / K` via any
     `K`-linear retraction `ℓ : L →ₗ[K] K` with `ℓ 1 = 1`.
   * `SplittingDomain` holds for `G.H`, `G.FirstExt`, `G.T`, `G.tateRees`,
     `G.relativeComplex.H`, and every scheme fiber `Family.fiberAt G.tateRees P`
     over EVERY char-2 field `K` (no algebraic closure or perfection hypothesis).
   * Concrete non-vacuity witness on `SL₂` over the imperfect field `𝔽₂(t)`.

3. **Algebraically closed representation strengthenings (`family.tex` L126–167):**
   * Equation `eq:row`: `G`-equivariant identification of `F^q (M_m / M_{m-1})` with
     `⨁_{λ ∈ Λ, h(λ) = m, d(λ) ≥ q} ∇(λ)`.
   * Explicit `SL₄` (`A₃`) height-12 degree-cutoff (`≥ 5`) illustration retaining
     `(0, 3, 0)` (degree `6`) and removing `(2, 0, 2)` (degree `4`).
   * Displayed height-graded Rees algebra isomorphism
     `gr_W (R^{(-1)}) ≃ₐ[Polynomial K] ⨁_{λ ∈ Λ} ∇(λ) · t^{-d(λ)} · K[t]`
     preserving the coefficientwise/intrinsic height filtration, `K[t]`-algebra
     structure, section multiplication, and rational `G`-action.
-/
namespace CharTwo
open AffineGroup Family FamilyFields DegreeTable
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
universe v

/-- Complete statement of the strengthened Section 11 theorems (`thm:relative` and `cor:strong`). -/
structure FamilyFieldsStatement : Prop where
  /-- Scalar extension `L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees` commuting with
  `Polynomial K → Polynomial L` over every characteristic-two field extension `L / K`. -/
  scalar_rees : ∀ (K L A : Type) [Field K] [CharP K 2] [Field L] [CharP L 2] [Algebra K L]
    [CommRing A] [Algebra K A] (G : AffineGroup K A),
    ∃ e : L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees,
      ∀ p : Polynomial K,
        e ((1 : L) ⊗ₜ[K] algebraMap (Polynomial K) G.tateRees p) =
          algebraMap (Polynomial L) (G.extendField L).tateRees (p.map (algebraMap K L))
  /-- Full Theorem 11.1 over EVERY characteristic-two field `K`: relative complex,
  total ring normality & Gorensteinness, fiber identifications, and fiber normality &
  Gorensteinness at EVERY prime `P : PrimeSpectrum (Polynomial K)`. -/
  relative_fields : ∀ (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive),
    red.RelativeAt.{v} ∧
    NormalGorensteinDomain K G.tateRees ∧
    (let _ : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex;
      NormalGorensteinDomain K G.relativeComplex.H) ∧
    (∀ P : PrimeSpectrum (Polynomial K),
      (Polynomial.X ∈ P.asIdeal →
        Nonempty (P.asIdeal.ResidueField ≃ₐ[K] K) ∧
        Nonempty (fiberAt G.tateRees P ≃ₐ[K] G.FirstExt) ∧
        Nonempty (fiberAt G.tateRees P ≃ₐ[K] G.H)) ∧
      (Polynomial.X ∉ P.asIdeal →
        Nonempty (fiberAt G.tateRees P ≃ₐ[P.asIdeal.ResidueField]
          (G.extendField P.asIdeal.ResidueField).T)) ∧
      (let _ := residueField_charP P;
        NormalGorensteinDomain P.asIdeal.ResidueField (fiberAt G.tateRees P)))
  /-- Equivalence of `SplittingDomain` and `StronglyFRegular` in the `F`-finite case. -/
  splitting_iff_stronglyFRegular : ∀ (R : Type) [CommRing R] [CharP R 2],
    StronglyFRegular R ↔ SplittingDomain R ∧ ∀ e : ℕ, Module.Finite R (Push R e)
  /-- Splitting descent along any field extension via any `K`-linear retraction with `ℓ 1 = 1`. -/
  splitting_descent : ∀ (K L R : Type) [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (ℓ : L →ₗ[K] K),
    ℓ 1 = 1 → SplittingDomain (L ⊗[K] R) → SplittingDomain R
  /-- Arbitrary-field Corollary 11.2 (`cor:strong`): `SplittingDomain` for `H`, `FirstExt`,
  `T`, `tateRees`, `relativeComplex.H`, and every scheme fiber over EVERY char-2 field `K`. -/
  splitting_fields : ∀ (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive →
    ArbitraryFieldSplitting G ∧
    (let _ : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex;
      SplittingDomain G.relativeComplex.H)
  /-- Concrete non-vacuity on `SL₂` over the imperfect characteristic-two field `𝔽₂(t)`. -/
  imperfect_witness :
    let _ := imperfectF2_charP;
    (∃ x : ImperfectF2, ¬ ∃ y : ImperfectF2, y ^ 2 = x) ∧
    (∃ x y : (SL2.group ImperfectF2).Point ImperfectF2, x * y ≠ y * x) ∧
    NormalGorensteinDomain ImperfectF2 (SL2.group ImperfectF2).tateRees ∧
    (∀ P : PrimeSpectrum (Polynomial ImperfectF2),
      let _ := residueField_charP P;
      NormalGorensteinDomain P.asIdeal.ResidueField
        (fiberAt (SL2.group ImperfectF2).tateRees P)) ∧
    ArbitraryFieldSplitting (SL2.group ImperfectF2)
  /-- Equation `eq:row` (`family.tex` L128–132) over `[IsAlgClosed K]`. -/
  row_cutoff : ∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data)
    (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ),
    (d.orderPiece red m q).map (e.sectionsAt m) =
      d.sectionSupport ((d.orderLabels red).aboveRow m q) ∧
    ∃ φ : d.orderPiece red m q ≃ₗ[K]
        (∀ i : (d.orderLabels red).aboveRow m q, d.nabla i.val.val),
      ∀ (g : G.Point K) (x : d.orderPiece red m q) (i : (d.orderLabels red).aboveRow m q),
        φ ⟨(d.tateHeightRep red m).onPoints g x.val,
            rowOrder_stable red m q g x.val x.property⟩ i =
          inducedAct d.weights i.val.val g (φ x i)
  /-- Explicit `SL₄` (`A₃`) height-12 degree-`≥ 5` illustration (`family.tex` L134–135). -/
  sl4_row_example :
    (∀ c : Fin 3 → ℕ, (typeA 3).DomSelfDual c →
      (((typeA 3).weightHeight (fun i => (c i : ℤ)) = 12 ∧
        5 ≤ (typeA 3).weightDegree (fun i => (c i : ℤ))) ↔
        (c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0))) ∧
    (∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
      [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data)
      (ht : HasType d (typeA 3)) (sc : SimplyConnected ht),
      (∀ x : d.Λ, x ∈ (d.orderLabels red).aboveRow 12 5 ↔ x.val = (3 : ℤ) • sc.omega 1) ∧
      (∃ x : d.Λ, x.val = (3 : ℤ) • sc.omega 1 ∧ d.height x.val = 12 ∧ d.degree x.val = 6 ∧
        x ∈ (d.orderLabels red).aboveRow 12 5) ∧
      (∃ y : d.Λ, y.val = (2 : ℤ) • sc.omega 0 + (2 : ℤ) • sc.omega 2 ∧
        d.height y.val = 12 ∧ d.degree y.val = 4 ∧
        y ∈ (d.orderLabels red).row 12 ∧ y ∉ (d.orderLabels red).aboveRow 12 5) ∧
      ∃ φ : d.orderPiece red 12 5 ≃ₗ[K] d.nabla ((3 : ℤ) • sc.omega 1),
        ∀ (g : G.Point K) (x : d.orderPiece red 12 5),
          φ ⟨(d.tateHeightRep red 12).onPoints g x.val,
              rowOrder_stable red 12 5 g x.val x.property⟩ =
            inducedAct d.weights ((3 : ℤ) • sc.omega 1) g (φ x))
  /-- Displayed height-graded Rees algebra isomorphism (`family.tex` L154–158):
  `gr_W (R^{(-1)}) ≃ₐ[Polynomial K] ⨁_{λ ∈ Λ} ∇(λ) · t^{-d(λ)} · K[t]`. -/
  height_graded_rees : ∀ (K A : Type) [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data), DisplayedHeightGraded d red

/-- Proof of all strengthened Section 11 assertions (`thm:relative` and `cor:strong`). -/
theorem familyFieldsTheorem : FamilyFieldsStatement.{v} where
  scalar_rees _ L _ _ _ _ _ _ _ _ G :=
    ⟨extendTateRees G L, extendTateRees_polynomial G L⟩
  relative_fields _ _ _ _ _ _ _ G red :=
    ⟨red.relativeAt,
      tateRees_normalGorensteinDomain G red,
      relativeHomology_normalGorensteinDomain G red,
      fun P =>
        ⟨fun hX => ⟨⟨residueAtZeroEquiv hX⟩, ⟨fiberAtZeroEquivFirstExt G red hX⟩,
            ⟨fiberAtZeroEquivH G red hX⟩⟩,
          fun hX => ⟨fiberAwayZeroEquiv G hX⟩,
          fiber_normalGorensteinDomain G red P⟩⟩
  splitting_iff_stronglyFRegular _ _ _ := stronglyFRegular_iff_splittingDomain
  splitting_descent _ _ _ _ _ _ _ _ ℓ hℓ h := SplittingDomain.descend_of_retraction ℓ hℓ h
  splitting_fields _ _ _ _ _ _ _ G red :=
    ⟨arbitraryFieldSplitting G red, relativeHomology_splittingDomain G red⟩
  imperfect_witness := sl2_imperfectF2_witness
  row_cutoff _ _ _ _ _ _ _ _ _ red _ _ e m q :=
    ⟨rowOrder_support red e m q, rowOrderEquiv red e m q, rowOrderEquiv_action red e m q⟩
  sl4_row_example :=
    ⟨sl4_height12_cutoff_five, fun _ _ _ _ _ _ _ _ _ red _ d ht sc =>
      ⟨sl4_aboveRow_twelve_five red ht sc,
        (sl4_twelve_retained_and_removed red ht sc).1,
        (sl4_twelve_retained_and_removed red ht sc).2,
        sl4_orderPiece_twelve_five red ht sc (d.tateRows red)⟩⟩
  height_graded_rees _ _ _ _ _ _ _ _ _ red _ d := displayedHeightGraded d red

end
end CharTwo
