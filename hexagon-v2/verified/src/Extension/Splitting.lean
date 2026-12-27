import Extension.ConstantRees
import Extension.Rigidity
import Extension.FixedVectorOrbit
import CharTwo.SymbolBiOrderComparison
import CharTwo.SymbolRootPositive
import CharTwo.CentralImages
import CharTwo.ComparisonActions
import CharTwo.FunctorLaws
import CharTwo.BarScalarNatural
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Perfect

/-!
# Strengthened Theorem A: Existence, Uniqueness, Compatibility, and Field Descent of the
Multiplicative Splitting (`thm:main`, `prop:fixed-vector`, `cor:intrinsic`, `eq:constant`, `cor:field`)

This module completes Track 2 of Phase 2B, establishing the full strengthened Theorem A
multiplicative splitting `φ : G.FirstExt ≃ₐ[K] G.T` of the order filtration `F` on Tate
cohomology `G.T`:

1. **Full stabilizer equality `J_{y_*} = J_X` (`prop:fixed-vector`) and explicit splitting
   construction (`cor:intrinsic`, `eq:splitting`):**
   Over any algebraically closed field `K` of characteristic two, combining
   `FixedVectorOrbit.stabilizer_yStar_le_stabilizer_X` with the finite-dimensional height-stage
   rank equality `Flag.Data.bifiltration_size` (`CharTwo.SymbolBiOrderComparison`) proves that
   `e_X : G.FirstExt →ₐ[K] A` and `e_{y_*} : G.T →ₐ[K] A` have the exact same image, yielding
   - a `G`-equivariant `K`-algebra isomorphism `φ : G.FirstExt ≃ₐ[K] G.T` with `e_{y_*} ∘ φ = e_X`,
   - the full stabilizer equality `J_{y_*} = J_X`, and
   - the symbol-lifting property `IsSplitting G red φ` via the corrected cascade curve `x̃(t)`
     (`RootWeights.correctedArc`) and `Arc.evalH_initial`.
2. **Unconditional existence & uniqueness over algebraically closed char-2 fields (`cor:intrinsic`,
   `eq:constant`):**
   Combining existence with `Rigidity.IsSplitting.unique` yields
   `existsUnique_splitting_algClosed` (`∃! φ, IsSplitting G red φ`) and the unconditional
   constant extended Rees isomorphism `Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees`.
3. **Compatibility (`thm:main`, `cor:intrinsic`, `prop:centralimages`):**
   - `splitting_commutes_iso`: naturality under any reductive group isomorphism (over every char-2
     field `K`).
   - `pullT_mem_F_iff_of_centralIsogeny` (`eq:induced-order`) and
     `splitting_commutes_centralIsogeny`: unconditional compatibility with every central isogeny
     `π : L.Hom G` (`CharTwo.AffineGroup.CentralIsogeny`).
   - `splitting_commutes_levi`: unconditional compatibility with restriction to every Levi
     subgroup `ι : L.Hom G` (centralizer of a central subset `S` in `L`), using
     `Rigidity.rigidity_at_n` exactly as in `baseline/cohomology.tex` L1693–1696.
4. **Galois descent & arbitrary ground fields (`cor:field`):**
   - `galois_invariant` and `galois_descend`: for any (finite or infinite) Galois extension
     `[IsGalois K L]`, a splitting over `L` descends uniquely to `K` by `Rigidity.IsSplitting.unique`
     and `InfiniteGalois.fixedField_fixingSubgroup`.
   - `existsUnique_splitting_perfect` and `constantReesEquiv_perfect`: **unconditional**
     existence & uniqueness of `φ` and `eq:constant` over **every perfect field `K` of
     characteristic two** (including `𝔽₂`, `𝔽_{2^n}`, etc.).
   - `existsUnique_splitting_of_perfect_model`, `existsUnique_splitting_of_separable_perfect_model`,
     and `existsUnique_splitting_of_split_basepoints`: descent to **arbitrary (possibly imperfect)**
     characteristic-two fields `K` for any reductive group defined over a perfect subfield or
     splitting over a Galois extension (matching `baseline/cohomology.tex` L1765–1787).
-/

namespace CharTwo.Extension.Splitting
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Family Frontier.Tate Polynomial
open CharTwo.Extension.ConstantRees CharTwo.Extension.RootWeights CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open scoped TensorProduct

attribute [local instance] ConstantRees.polyExtAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem base_ground {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (g : G.Point K) : base K g = g := by
  ext u
  exact Algebra.algebraMap_self_apply _

private theorem conj_sq_one_s {M : Type*} [Group M] {g n : M} (hn : n ^ 2 = 1) :
    (g * n * g⁻¹) ^ 2 = 1 := by
  rw [sq] at hn ⊢
  calc g * n * g⁻¹ * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
    _ = 1 := by rw [hn, mul_one, mul_inv_cancel]

private theorem add_sq_char2_s {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

/-! ### Part 1: Orbit & stabilizer equality at `y_*` and existence of `IsSplitting` over `K̄` -/

section AlgClosedExistence

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [IsAlgClosed K] in
/-- Helper: `involutionEval` translates along conjugation `g * n * g⁻¹ = y`. -/
theorem involutionEval_translate (s : G.Smooth) {n y : G.Point K} (hn : n ^ 2 = 1)
    (hy : y ^ 2 = 1) (g : G.Point K) (hgy : g * n * g⁻¹ = y) :
    involutionEval y hy = (involutionEval n hn).comp ((G.involutionAction s).act g⁻¹) := by
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [involutionEval_restrict, AlgHom.comp_apply, G.involution_act, actI, Hom.pullI_restrict,
    involutionEval_restrict]
  have hpt : (conjugate g⁻¹).point n = g * n * g⁻¹ := by
    rw [conjugate_point, base_ground, inv_inv]
  rw [← Hom.point_eval, hpt, hgy]

omit [IsAlgClosed K] in
/-- Helper: `g ∈ (G.involutionAction s).stabilizer (involutionEval y hy) ↔ g * y * g⁻¹ = y`. -/
theorem mem_involution_stabilizer_iff (s : G.Smooth) {y : G.Point K} (hy : y ^ 2 = 1)
    (g : G.Point K) :
    g ∈ (G.involutionAction s).stabilizer (involutionEval y hy) ↔ g * y * g⁻¹ = y := by
  have hinv : g⁻¹ ∈ (G.involutionAction s).stabilizer (involutionEval y hy) ↔ g * y * g⁻¹ = y := by
    rw [AlgebraAction.mem_stabilizer]
    constructor
    · intro h
      apply Point.ext
      apply AlgHom.ext
      intro a
      have ha := DFunLike.congr_fun h (Inversion.restrict G.σ a)
      rw [AlgHom.comp_apply, G.involution_act, actI, Hom.pullI_restrict,
        involutionEval_restrict, involutionEval_restrict] at ha
      have hpt : (conjugate g⁻¹).point y = g * y * g⁻¹ := by
        rw [conjugate_point, base_ground, inv_inv]
      rwa [← Hom.point_eval, hpt] at ha
    · intro h
      apply AlgHom.ext
      intro b
      obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ b
      rw [AlgHom.comp_apply, G.involution_act, actI, Hom.pullI_restrict,
        involutionEval_restrict, involutionEval_restrict]
      have hpt : (conjugate g⁻¹).point y = g * y * g⁻¹ := by
        rw [conjugate_point, base_ground, inv_inv]
      rw [← Hom.point_eval, hpt, h]
  constructor
  · intro hg
    exact hinv.mp (((G.involutionAction s).stabilizer (involutionEval y hy)).inv_mem hg)
  · intro hgy
    have := hinv.mpr hgy
    simpa only [inv_inv] using
      ((G.involutionAction s).stabilizer (involutionEval y hy)).inv_mem this

omit [IsAlgClosed K] in
/-- Helper: `g ∈ (G.coneAction s).stabilizer (coneEval x hx) ↔ localAd g x = x`. -/
theorem mem_cone_stabilizer_iff (s : G.Smooth) {x : G.lie} (hx : G.rsq x = 0)
    (g : G.Point K) :
    g ∈ (G.coneAction s).stabilizer (coneEval x hx) ↔ localAd g x = x := by
  have hinv : g⁻¹ ∈ (G.coneAction s).stabilizer (coneEval x hx) ↔ localAd g x = x := by
    rw [AlgebraAction.mem_stabilizer]
    constructor
    · intro h
      have hgx_rsq : G.rsq (localAd g x) = 0 := by rw [localAd_sq, hx, map_zero]
      have heq := coneEval_translate s x hx g hgx_rsq rfl
      have hce : coneEval (localAd g x) hgx_rsq = coneEval x hx := heq.trans h
      apply Subtype.ext
      apply Dual.ext
      intro a
      have hq := DFunLike.congr_fun hce (G.polyD.restrict (G.linearJet a))
      rw [coneEval_poly, coneEval_poly] at hq
      change G.model.atVector (localAd g x) (G.model.linear (G.jetCovector a)) =
        G.model.atVector x (G.model.linear (G.jetCovector a)) at hq
      rw [Restricted.atVector_linear, Restricted.atVector_linear] at hq
      exact hq
    · intro h
      have heq := coneEval_translate s x hx g hx h
      exact heq.symm
  constructor
  · intro hg
    exact hinv.mp (((G.coneAction s).stabilizer (coneEval x hx)).inv_mem hg)
  · intro hgx
    have := hinv.mpr hgx
    simpa only [inv_inv] using ((G.coneAction s).stabilizer (coneEval x hx)).inv_mem this

omit [IsAlgClosed K] in
/-- Helper: `(G.involutionAction s).pullOrbit y red.tateEvaluation.toAlgHom` intertwines
`G.tateAction.act g` with `G.regularL g`. -/
theorem pullOrbit_tate_act (red : G.Reductive) (y : G.Involutions →ₐ[K] K)
    (g : G.Point K) (t : G.T) :
    (G.involutionAction red.smooth).pullOrbit y red.tateEvaluation.toAlgHom
      (G.tateAction.act g t) =
      G.regularL g ((G.involutionAction red.smooth).pullOrbit y red.tateEvaluation.toAlgHom t) := by
  obtain ⟨Y, hY, hrat⟩ := red.tateEvaluation_rational
  rw [AlgebraAction.pullOrbit_apply, AlgebraAction.pullOrbit_apply,
    AlgEquiv.coe_toAlgHom, ← hrat.act g t]
  have hact : (Y.act g (red.tateEvaluation t)).val =
      (G.involutionAction red.smooth).act g (red.tateEvaluation t).val :=
    (AlgebraAction.Equivariant.on_act hY g (red.tateEvaluation t)).symm
  rw [hact, AlgebraAction.orbitAt_act]

omit [IsAlgClosed K] in
/-- Helper: `(G.coneAction s).pullOrbit y red.extEvaluation.toAlgHom` intertwines
`G.extAction.act g` with `G.regularL g`. -/
theorem pullOrbit_ext_act (red : G.Reductive) (y : G.Cone →ₐ[K] K)
    (g : G.Point K) (x : G.FirstExt) :
    (G.coneAction red.smooth).pullOrbit y red.extEvaluation.toAlgHom
      (G.extAction.act g x) =
      G.regularL g ((G.coneAction red.smooth).pullOrbit y red.extEvaluation.toAlgHom x) := by
  obtain ⟨Y, hY, hrat⟩ := red.extEvaluation_rational
  rw [AlgebraAction.pullOrbit_apply, AlgebraAction.pullOrbit_apply,
    AlgEquiv.coe_toAlgHom, ← hrat.act g x]
  have hact : (Y.act g (red.extEvaluation x)).val =
      (G.coneAction red.smooth).act g (red.extEvaluation x).val :=
    (AlgebraAction.Equivariant.on_act hY g (red.extEvaluation x)).symm
  rw [hact, AlgebraAction.orbitAt_act]

private theorem submodule_surjective_of_finrank_eq {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (V : Submodule K M) (W : Submodule K N)
    [Module.Finite K V] [Module.Finite K W]
    (f : M →ₗ[K] N) (hf_maps : ∀ x ∈ V, f x ∈ W) (hf_inj : Function.Injective f)
    (hrank : Module.finrank K W = Module.finrank K V) :
    ∀ y ∈ W, ∃ x ∈ V, f x = y := by
  let fm : V →ₗ[K] W :=
    { toFun := fun x => ⟨f x.val, hf_maps x.val x.property⟩
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul f c x.val) }
  have hfm_inj : Function.Injective fm := fun x₁ x₂ h =>
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hfm_surj : Function.Surjective fm :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank.symm).mp hfm_inj
  intro y hy
  obtain ⟨x, hx⟩ := hfm_surj ⟨y, hy⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- Helper: `(c.orbit.evaluate (cls a)).coeff q` evaluated at `g` equals `g.eval (e_X y)` where
`y = symbol (orderRepresentative a ha)`. -/
theorem orbit_evaluate_coeff_initial (red : G.Reductive) (c : G.Arc K)
    {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) (g : G.Point K) :
    (Polynomial.mapAlgHom g.eval (c.orbit.evaluate (Symbol.cls G.σ.toRingHom a))).coeff q =
      g.eval ((G.coneAction red.smooth).pullOrbit
        (coneEval c.tangent c.tangent_rsq) red.extEvaluation.toAlgHom
        ((Direct.maps red).symbol (G.orderRepresentative a ha))) := by
  let := red.domain
  have h0 : c.orbit.evaluate (Symbol.cls G.σ.toRingHom a) = c.orbit.family a.val := rfl
  have h1 : (Polynomial.mapAlgHom g.eval (c.orbit.evaluate (Symbol.cls G.σ.toRingHom a))).coeff q =
      g.eval ((c.orbit.family a.val).coeff q) := by
    rw [h0, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
    rfl
  have horb : (G.coneAction red.smooth).orbitAt (coneEval c.tangent c.tangent_rsq) =
      c.orbit.coneVelocity :=
    (congrArg ((G.coneAction red.smooth).orbitAt) c.coneVelocity_eq_coneEval.symm).trans
      (c.orbit_cone red.smooth)
  have hsym : (Direct.maps red).symbol (G.orderRepresentative a ha) =
      G.barExt (G.initialClass red.smooth a ha) :=
    red.orderSumSymbol_initial a ha
  rw [h1, ← c.orbit.evalH_initial red.smooth a ha, hsym, AlgebraAction.pullOrbit_apply,
    AlgEquiv.coe_toAlgHom, red.extEvaluation_bar, horb]
  rfl

/-- Helper: given `y = g * n * g⁻¹`, translating `o.group` from `n` to `y` preserves
injectivity and the image description `squareSet (G.rightInvariants J_y)`. -/
theorem pullOrbit_tate_translate_props (red : G.Reductive) {F : G.Flag} {d : F.Data}
    {n y : G.Point K} (hn : n ^ 2 = 1) (hy : y ^ 2 = 1) (g : G.Point K)
    (hgy : g * n * g⁻¹ = y)
    (hrow : (G.involutionAction red.smooth).OrbitRow (involutionEval n hn)
      red.tateEvaluation.toAlgHom F d.D) :
    Function.Injective
      ((G.involutionAction red.smooth).pullOrbit (involutionEval y hy)
        red.tateEvaluation.toAlgHom) ∧
    (((G.involutionAction red.smooth).pullOrbit (involutionEval y hy)
        red.tateEvaluation.toAlgHom).range : Set A) =
      AlgebraAction.squareSet (G.rightInvariants
        ((G.involutionAction red.smooth).stabilizer (involutionEval y hy))) := by
  let X := G.involutionAction red.smooth
  let zn := involutionEval n hn
  let zy := involutionEval y hy
  let f := red.tateEvaluation.toAlgHom
  have htr : zy = zn.comp (X.act g⁻¹) := involutionEval_translate red.smooth hn hy g hgy
  have hbounds_n : X.OrbitBounds zn f := ⟨hrow.algebra_embedding, fun a ha => by
    have : a ^ 2 ∈ AlgebraAction.squareSet (G.rightInvariants (X.stabilizer zn)) := ⟨a, ha, rfl⟩
    rw [← hrow.image] at this
    exact this⟩
  have hbounds_y : X.OrbitBounds zy f := hbounds_n.translate htr
  refine ⟨hbounds_y.detect, ?_⟩
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    exact X.orbitAt_root zy red.smooth (f t).property
  · rintro ⟨b, hb, rfl⟩
    exact hbounds_y.lower b hb

section FixedFrameSplitting

variable {F : G.Flag} {d : F.Data} {p : d.RootGroups} (fr : NCompatFrame p)

/-- Helper: `yStar` has square `1`. -/
theorem yStar_sq_one (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hp : d.PositiveHeights) (hw : d.InvolutiveLongest) :
    (yStar hex hp (fr.toRootGroups hs hnod hrank)) ^ 2 = 1 := by
  let pStar := fr.toRootGroups hs hnod hrank
  let hstrStar := (fr.toRootGroups_rootSpaces hs hnod hrank).support.strong pStar
  rw [sq]
  change correctedPoint hex hp pStar 1 * correctedPoint hex hp pStar 1 = 1
  nth_rw 1 [← correctedPoint_inv hex hs.support hp hw pStar hstrStar 1]
  exact inv_mul_cancel _

/-- **Existence of the Theorem A splitting & full stabilizer equality `J_{y_*} = J_X`
(`prop:fixed-vector`, `cor:intrinsic`, `eq:splitting`)** for a fixed `n`-compatible frame `fr`. -/
theorem splitting_of_frame (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstr := hs.support.strong p
    let y := yStar hex hp pStar
    let X := (p.curve hstr).tangent
    let hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    ((G.involutionAction red.smooth).stabilizer (involutionEval y hy) =
      (G.coneAction red.smooth).stabilizer (coneEval X hX)) ∧
    ∃ φ : G.FirstExt ≃ₐ[K] G.T,
      IsSplitting G red φ ∧
      ∀ x : G.FirstExt,
        (G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom (φ x) =
        (G.coneAction red.smooth).pullOrbit (coneEval X hX) red.extEvaluation.toAlgHom x := by
  let := red.domain
  let pStar := fr.toRootGroups hs hnod hrank
  let hstr := hs.support.strong p
  let hstrStar := (fr.toRootGroups_rootSpaces hs hnod hrank).support.strong pStar
  let y := yStar hex hp pStar
  let X := (p.curve hstr).tangent
  have hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
  have hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
  obtain ⟨hn_rc, hX_rc, _, o⟩ := (d.orbits red).manuscript rc
  obtain ⟨hn_eq, _, hX_eq⟩ := rc.realizes he
  have hX_eq' : X = rc.X := hX_eq hstr
  have hn_p : p.n ^ 2 = 1 := hn_eq.symm ▸ hn_rc
  have hgroup_p : (G.involutionAction red.smooth).OrbitRow (involutionEval p.n hn_p)
      red.tateEvaluation.toAlgHom F d.D := by
    have heq : involutionEval p.n hn_p = involutionEval rc.n hn_rc := by
      apply AlgHom.ext; intro b
      obtain ⟨a, rfl⟩ := Inversion.restrict_surjective G.σ b
      rw [involutionEval_restrict, involutionEval_restrict, hn_eq]
    rw [heq]; exact o.group
  have hlie_X : (G.coneAction red.smooth).OrbitRow (coneEval X hX)
      red.extEvaluation.toAlgHom F d.D := by
    have heq : coneEval X hX = coneEval rc.X hX_rc := by
      apply AlgHom.ext; intro b
      obtain ⟨a, rfl⟩ := G.polyD.restrict_surjective b
      rw [coneEval_poly, coneEval_poly, hX_eq']
    rw [heq]; exact o.lie
  have hdeg_X : ∀ (q : ℕ) (x : G.FirstExt), x ∈ G.FirstExtq q →
      d.EtaDegree q ((G.coneAction red.smooth).pullOrbit (coneEval X hX)
        red.extEvaluation.toAlgHom x) := by
    intro q x hx
    have heq : coneEval X hX = coneEval rc.X hX_rc := by
      apply AlgHom.ext; intro b
      obtain ⟨a, rfl⟩ := G.polyD.restrict_surjective b
      rw [coneEval_poly, coneEval_poly, hX_eq']
    rw [heq]
    exact ((o.degree q _).mp ⟨x, hx, rfl⟩).2
  -- Step 1: Translate `o.group` from `p.n` to `y = g * p.n * g⁻¹` using `exists_z_conjugation`.
  obtain ⟨g, hgn, _⟩ := exists_z_conjugation fr red hs hnod hrank hex hp hw
  obtain ⟨hey_inj, hey_range⟩ :=
    pullOrbit_tate_translate_props red hn_p hy g hgn hgroup_p
  set ey := (G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom
  set eX := (G.coneAction red.smooth).pullOrbit (coneEval X hX) red.extEvaluation.toAlgHom
  set Jy := (G.involutionAction red.smooth).stabilizer (involutionEval y hy)
  set JX := (G.coneAction red.smooth).stabilizer (coneEval X hX)
  -- Step 2: Stabilizer containment `J_y ≤ J_X` gives `eX.range ≤ ey.range`.
  have hJy_le_JX : Jy ≤ JX := by
    intro h hh
    rw [mem_cone_stabilizer_iff red.smooth hX]
    exact stabilizer_yStar_le_stabilizer_X fr red hs hnod hrank hex hp hw himp hopp h
      ((mem_involution_stabilizer_iff red.smooth hy h).mp hh)
  have hinv_le : G.rightInvariants JX ≤ G.rightInvariants Jy := fun a ha h hh =>
    ha h (hJy_le_JX hh)
  have hrange_le : eX.range ≤ ey.range := by
    intro a ha
    have ha' : a ∈ AlgebraAction.squareSet (G.rightInvariants JX) := by
      rw [← hlie_X.image]; exact ha
    obtain ⟨b, hb, rfl⟩ := ha'
    have hmem : b ^ 2 ∈ (ey.range : Set A) := by
      rw [hey_range]; exact ⟨b, hinv_le hb, rfl⟩
    exact hmem
  -- Step 3: Construct the injective `K`-algebra hom `φ₀ : G.FirstExt →ₐ[K] G.T` with `ey (φ₀ x) = eX x`.
  have hφ₀_ex : ∀ x : G.FirstExt, ∃ t : G.T, ey t = eX x := fun x => hrange_le ⟨x, rfl⟩
  choose φ₀_fun hφ₀_eq using hφ₀_ex
  let φ₀ : G.FirstExt →ₐ[K] G.T :=
    { toFun := φ₀_fun
      map_one' := hey_inj (by rw [hφ₀_eq, map_one, map_one])
      map_mul' := fun x₁ x₂ => hey_inj (by rw [hφ₀_eq, map_mul, map_mul, hφ₀_eq, hφ₀_eq])
      map_zero' := hey_inj (by rw [hφ₀_eq, map_zero, map_zero])
      map_add' := fun x₁ x₂ => hey_inj (by rw [hφ₀_eq, map_add, map_add, hφ₀_eq, hφ₀_eq])
      commutes' := fun c => hey_inj (by rw [hφ₀_eq, AlgHom.commutes, AlgHom.commutes]) }
  have hφ₀_inj : Function.Injective φ₀ := fun x₁ x₂ h =>
    hlie_X.algebra_embedding (by rw [← hφ₀_eq, ← hφ₀_eq]; exact congrArg ey h)
  have hφ₀_act : ∀ (h : G.Point K) (x : G.FirstExt),
      G.tateAction.act h (φ₀ x) = φ₀ (G.extAction.act h x) := fun h x => by
    apply hey_inj
    have hL : ey (G.tateAction.act h (φ₀ x)) = G.regularL h (ey (φ₀ x)) :=
      pullOrbit_tate_act red (involutionEval y hy) h (φ₀ x)
    have hR : ey (φ₀ (G.extAction.act h x)) = G.regularL h (eX x) := by
      change ey (φ₀_fun (G.extAction.act h x)) = _
      rw [hφ₀_eq]
      exact pullOrbit_ext_act red (coneEval X hX) h x
    rw [hL, hR]
    exact congrArg (G.regularL h) (hφ₀_eq x)
  -- Step 4: Surjectivity of `φ₀` via height-stage finite-dimensional rank equality `d.bifiltration_size`.
  let uφ₀ : Untwist K G.FirstExt →ₐ[K] Untwist K G.T := Untwist.extend φ₀
  have huφ₀_inj : Function.Injective uφ₀ := fun x₁ x₂ h =>
    (Untwist.of K G.FirstExt).symm.injective (hφ₀_inj ((Untwist.of K G.T).injective h))
  have huφ₀_act : ∀ (h : G.Point K) (x : Untwist K G.FirstExt),
      (G.tateUntwist red.smooth).rep.onPoints h (uφ₀ x) =
        uφ₀ ((G.extUntwist red.smooth).rep.onPoints h x) := fun h x => by
    rw [AlgebraAction.act_rep, AlgebraAction.act_rep]
    apply (Untwist.of K G.T).symm.injective
    change ((G.tateUntwist red.smooth).act h (uφ₀ x)).val =
      (uφ₀ ((G.extUntwist red.smooth).act h x)).val
    unfold AffineGroup.tateUntwist AffineGroup.extUntwist
    rw [AlgebraAction.untwist_act, AlgebraAction.untwist_act]
    exact hφ₀_act h x.val
  have huφ₀_level : ∀ (m : ℤ) (x : Untwist K G.FirstExt),
      x ∈ d.extLevel red m → uφ₀ x ∈ d.tateLevel red m := fun m x hx =>
    (d.split (G.extUntwist red.smooth).rep).level_map (d.split (G.tateUntwist red.smooth).rep)
      uφ₀.toLinearMap (fun h y => (huφ₀_act h y).symm) hx
  have huφ₀_surj : Function.Surjective uφ₀ := by
    intro z
    obtain ⟨m, hm⟩ := d.W_exhaustive (G.tateUntwist red.smooth).rep z
    obtain ⟨hfin_t, hfin_e, hrank_eq⟩ := d.bifiltration_size red m
    have : Module.Finite K (d.tateLevel red m) := hfin_t
    have : Module.Finite K (d.extLevel red m) := hfin_e
    obtain ⟨x, _, hx⟩ := submodule_surjective_of_finrank_eq
      (d.extLevel red m) (d.tateLevel red m) uφ₀.toLinearMap
      (huφ₀_level m) huφ₀_inj hrank_eq z hm
    exact ⟨x, hx⟩
  have hφ₀_surj : Function.Surjective φ₀ := fun t => by
    obtain ⟨x, hx⟩ := huφ₀_surj (Untwist.of K G.T t)
    exact ⟨x.val, (Untwist.of K G.T).injective hx⟩
  let φ : G.FirstExt ≃ₐ[K] G.T := AlgEquiv.ofBijective φ₀ ⟨hφ₀_inj, hφ₀_surj⟩
  have hφ_orbit : ∀ x : G.FirstExt, ey (φ x) = eX x := hφ₀_eq
  -- Step 5: Deduce full stabilizer equality `J_y = J_X` from `eX.range = ey.range`.
  have hJy_eq_JX : Jy = JX := by
    apply le_antisymm hJy_le_JX
    intro h hh
    have hsq_eq : AlgebraAction.squareSet (G.rightInvariants JX) =
        AlgebraAction.squareSet (G.rightInvariants Jy) := by
      rw [← hlie_X.image, ← hey_range]
      ext a
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨φ x, hφ_orbit x⟩
      · rintro ⟨t, rfl⟩; obtain ⟨x, rfl⟩ := φ.surjective t; exact ⟨x, (hφ_orbit x).symm⟩
    have hinv_eq : G.rightInvariants JX = G.rightInvariants Jy := by
      apply le_antisymm hinv_le
      intro b hb
      have hb2 : b ^ 2 ∈ AlgebraAction.squareSet (G.rightInvariants JX) := by
        rw [hsq_eq]; exact ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hcb⟩ := hb2
      let := G.coordinate_char
      have hbc : c = b := frobenius_inj A 2 hcb
      rwa [← hbc]
    rw [mem_involution_stabilizer_iff red.smooth hy]
    apply Point.ext
    apply AlgHom.ext
    intro a
    set oa := (G.involutionAction red.smooth).orbitAt (involutionEval y hy) (Inversion.restrict G.σ a)
    have hoa_Jy : oa ∈ G.rightInvariants Jy :=
      (G.involutionAction red.smooth).orbitAt_invariant (involutionEval y hy) _
    have hoa_JX : oa ∈ G.rightInvariants JX := hinv_eq.symm ▸ hoa_Jy
    have hfix_oa : G.rightPull h oa = oa := hoa_JX h hh
    have hev1 := congrArg (fun f : A => (1 : G.Point K).eval f) hfix_oa
    have hev1' : h.eval oa = (1 : G.Point K).eval oa := by
      have hr := G.regular_right oa h 1
      rw [one_mul] at hr
      exact hr.symm.trans hev1
    have hlhs := DFunLike.congr_fun (involution_orbit_test y hy red.smooth h) a
    have hrhs := DFunLike.congr_fun (involution_orbit_test y hy red.smooth (1 : G.Point K)) a
    simp only [AlgHom.comp_apply] at hlhs hrhs
    rw [one_mul, inv_one, mul_one] at hrhs
    change (h * base K y * h⁻¹).eval a = (base K y).eval a
    rw [← hlhs, ← hrhs]
    exact hev1'
  -- Step 6: Prove `IsSplitting G red φ` using the corrected cascade curve `cCorr`.
  refine ⟨hJy_eq_JX, φ, ⟨?_, ?_⟩, hφ_orbit⟩
  · -- `equivariant`: upgrade pointwise equivariance via `rationalIso_of_points`.
    exact rationalIso_of_points (G.separating_of_smooth red.smooth) hφ₀_act
  · -- `lifts`: compare `cCorr.orbit.evaluate (φ x)` against `C (u.eval (eX x)) * X ^ q`.
    intro q x hx
    by_cases hzero : φ x = 0
    · have hx0 : x = 0 := φ.injective (hzero.trans (map_zero φ).symm)
      subst hx0
      refine ⟨by rw [map_zero]; exact Ideal.zero_mem _, ?_⟩
      have hterm0 : G.orderTerm (q : ℤ) (φ 0)
          ((G.orderAt_nat q).symm ▸ (by rw [map_zero]; exact Ideal.zero_mem _)) = 0 := by
        rw [G.orderTerm_zero_iff]
        rw [map_zero]
        exact Ideal.zero_mem _
      rw [hterm0, map_zero]
    · -- Since `G.F` is separated, find exact order `r` with `φ x ∈ G.F r` and `φ x ∉ G.F (r + 1)`.
      have hnot_all : ∃ N : ℕ, φ x ∉ G.F N := by
        by_contra hall
        push Not at hall
        have hmem_inf : φ x ∈ ⨅ j : ℤ, G.orderAt j := by
          rw [Submodule.mem_iInf]
          intro j
          by_cases hj : j ≤ 0
          · rw [(Direct.comparison red).nonpositive j hj]; trivial
          · have hnat : j = (j.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            rw [hnat, G.orderAt_nat]
            exact hall j.toNat
        rw [(Direct.comparison red).separated] at hmem_inf
        exact hzero hmem_inf
      classical
      let N := Nat.find hnot_all
      have hN_spec : φ x ∉ G.F N := Nat.find_spec hnot_all
      have hN_pos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0] at hN_spec
        have htop : G.F 0 = ⊤ := by
          rw [← G.orderAt_nat 0]
          exact (Direct.comparison red).nonpositive 0 le_rfl
        rw [htop] at hN_spec
        exact hN_spec trivial
      let r : ℕ := N - 1
      have hr_mem : φ x ∈ G.F r := by
        by_contra hnot
        exact Nat.find_min hnot_all (by omega : r < N) hnot
      have hr1_not : φ x ∉ G.F (r + 1) := by
        rw [show r + 1 = N by omega]; exact hN_spec
      -- Representative `a ∈ fixedRing G.σ` with `a.val ∈ G.m ^ r` and `cls a = φ x`.
      have hrep := ((Direct.comparison red).representative (r : ℤ) (φ x)).mp
        ((G.orderAt_nat r).symm ▸ hr_mem)
      obtain ⟨a, ha_pow, ha_cls⟩ := hrep
      have ha_pow' : a.val ∈ G.m ^ r := by simpa only [Int.toNat_natCast] using ha_pow
      let term_r := G.orderTerm (r : ℤ) (φ x) ((G.orderAt_nat r).symm ▸ hr_mem)
      have hterm_eq : G.orderRepresentative a ha_pow' = term_r := G.orderTerm_congr ha_cls
      let z : G.FirstExt := (Direct.maps red).symbol term_r
      have hz_ne : z ≠ 0 := by
        intro hz0
        have htr0 : term_r = 0 := (Direct.maps red).symbol.injective (hz0.trans (map_zero _).symm)
        have hm1 := (G.orderTerm_zero_iff (r : ℤ) (φ x) ((G.orderAt_nat r).symm ▸ hr_mem)).mp htr0
        rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, G.orderAt_nat] at hm1
        exact hr1_not hm1
      -- Build the corrected cascade arc `cCorr`.
      let cCorr : G.Arc K := correctedArc hex hs.support hp hw pStar hstrStar
      have hcCorr_one : cCorr.specialize 1 = y := correctedArc_at hex hs.support hp hw pStar hstrStar 1
      have hcCorr_tan : cCorr.tangent = X := by
        rw [correctedArc_tangent hex hs.support hp hw pStar hstrStar]
        have h1 : (pStar.curve hstrStar).tangent = ∑ i : d.cascade, (pStar.member i).minus.vector := by
          rw [← pStar.tangent_sum hstrStar, ← Finset.sum_attach d.cascade pStar.vectors,
            Finset.attach_eq_univ]
          exact Finset.sum_congr rfl fun i _ => pStar.vectors_eq (d.recursion.subset i.property)
        have h2 : (p.curve hstr).tangent = ∑ i : d.cascade, (p.member i).minus.vector := by
          rw [← p.tangent_sum hstr, ← Finset.sum_attach d.cascade p.vectors,
            Finset.attach_eq_univ]
          exact Finset.sum_congr rfl fun i _ => p.vectors_eq (d.recursion.subset i.property)
        dsimp only [X]
        rw [h1, h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fr.toRootGroups_member hs hnod hrank hex hw i]
      have hcCorr_dil : cCorr.Dilates d := correctedArc_dilates hex hs.support hp hw pStar hstrStar
      -- Key polynomial identity for every `u : G.Point K`:
      -- `mapAlgHom u.eval (cCorr.orbit.evaluate (φ x)) = C (u.eval (eX x)) * X ^ q`.
      have hpoly_u : ∀ u : G.Point K,
          Polynomial.mapAlgHom u.eval (cCorr.orbit.evaluate (φ x)) =
            Polynomial.C (u.eval (eX x)) * Polynomial.X ^ q := by
        intro u
        apply poly_units_ext
        intro s
        obtain ⟨w_val, hw_sq⟩ := IsAlgClosed.exists_pow_nat_eq (s : K) (by decide : 0 < 2)
        have hw_ne : w_val ≠ 0 := fun h0 => s.ne_zero (by rw [← hw_sq, h0, zero_pow (by decide)])
        let w : Kˣ := Units.mk0 w_val hw_ne
        have hs_eq : (s : K) = (w : K) ^ 2 := by rw [← hw_sq]; rfl
        rw [hs_eq]
        -- LHS evaluation at `(w : K) ^ 2` via `cCorr.orbit_eval` and `cCorr.conjugated_atScalar`.
        have hlhs : (Polynomial.mapAlgHom u.eval (cCorr.orbit.evaluate (φ x))).eval ((w : K) ^ 2) =
            (u * (F.T.τ (cocharacter d.η w))⁻¹).eval (ey (φ x)) := by
          rw [← ha_cls]
          have h1 : cCorr.orbit.evaluate (Symbol.cls G.σ.toRingHom a) = cCorr.orbit.family a.val := rfl
          rw [h1, cCorr.orbit_eval u a.val]
          have hpt := cCorr.conjugated_atScalar u ((w : K) ^ 2)
          have hev := congrArg (fun pt : G.Point K => pt.eval a.val) hpt
          rw [Point.extend_eval, Arc.atScalar_eval, Algebra.algebraMap_self_apply] at hev
          rw [hev]
          have hspec : cCorr.specialize ((w : K) ^ 2) =
              (F.T.τ (cocharacter d.η w))⁻¹ * y * F.T.τ (cocharacter d.η w) := by
            rw [← hcCorr_one]
            simpa only [mul_one] using (hcCorr_dil w 1).symm
          have hconj : u * base K (cCorr.specialize ((w : K) ^ 2)) * u⁻¹ =
              (u * (F.T.τ (cocharacter d.η w))⁻¹) * base K y *
                (u * (F.T.τ (cocharacter d.η w))⁻¹)⁻¹ := by
            rw [base_ground, base_ground, hspec, mul_inv_rev, inv_inv]
            simp only [mul_assoc]
          rw [hconj]
          have horb := DFunLike.congr_fun
            (involution_orbit_test y hy red.smooth (u * (F.T.τ (cocharacter d.η w))⁻¹)) a.val
          rw [AlgHom.comp_apply, AlgHom.comp_apply] at horb
          rw [← horb]
          dsimp only [ey]
          rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, red.tateEvaluation_fixed]
        rw [hlhs, hφ_orbit x, hdeg_X q x hx u w]
        rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_comm 2 q, mul_comm]
      -- Extract coefficient `r` on both sides via `orbit_evaluate_coeff_initial`!
      have hcoeff_u : ∀ u : G.Point K,
          u.eval (eX z) = if r = q then u.eval (eX x) else 0 := by
        intro u
        have hc1 := orbit_evaluate_coeff_initial red cCorr a ha_pow' u
        rw [ha_cls, hterm_eq] at hc1
        have hce : coneEval cCorr.tangent cCorr.tangent_rsq = coneEval X hX := by
          apply AlgHom.ext; intro b
          obtain ⟨qpoly, rfl⟩ := G.polyD.restrict_surjective b
          rw [coneEval_poly, coneEval_poly, hcCorr_tan]
        rw [hce] at hc1
        rw [← hc1, hpoly_u u, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> simp
      -- Since `z ≠ 0`, `eX z ≠ 0`, so `∃ u₀, u₀.eval (eX z) ≠ 0`, forcing `r = q`!
      have heXz_ne : eX z ≠ 0 := fun h0 =>
        hz_ne (hlie_X.algebra_embedding (h0.trans (map_zero eX).symm))
      have hex_u0 : ∃ u₀ : G.Point K, u₀.eval (eX z) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact heXz_ne (G.separating_of_smooth red.smooth fun u => (hall u).trans (map_zero _).symm)
      obtain ⟨u₀, hu₀⟩ := hex_u0
      have hrq : r = q := by
        by_contra hne
        have := hcoeff_u u₀
        rw [ite_eq_right hne] at this
        exact hu₀ this
      subst hrq
      refine ⟨hr_mem, ?_⟩
      -- Now `∀ u, u.eval (eX z) = u.eval (eX x)`, so `z = x`!
      apply hlie_X.algebra_embedding
      apply G.separating_of_smooth red.smooth
      intro u
      have hu := hcoeff_u u
      rwa [ite_eq_left rfl] at hu

/-- Full stabilizer equality `J_{y_*} = J_X` (`prop:fixed-vector`, `baseline/cohomology.tex` L1220). -/
theorem stabilizer_yStar_eq_stabilizer_X (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstr := hs.support.strong p
    let y := yStar hex hp pStar
    let X := (p.curve hstr).tangent
    let hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    (G.involutionAction red.smooth).stabilizer (involutionEval y hy) =
      (G.coneAction red.smooth).stabilizer (coneEval X hX) :=
  (splitting_of_frame fr red rc hs he hnod hrank hex hp hw himp hopp).1

end FixedFrameSplitting

/-! ### Part 2: Unconditional existence & uniqueness over algebraically closed char-2 fields -/

/-- **Unconditional existence & uniqueness of the Theorem A multiplicative splitting (`cor:intrinsic`,
`thm:main`)** over every algebraically closed field `K` of characteristic two. -/
theorem existsUnique_splitting_algClosed (red : G.Reductive) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  let := red.domain
  obtain ⟨r, ⟨p0⟩⟩ := G.scheme_pair_exists red
  let F := p0.flag red
  obtain ⟨d⟩ := p0.has_data red
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex : d.Expansion := hs.lattice hrank.central
  have hp : d.PositiveHeights := hs.support.signed.positive
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  have hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  obtain ⟨_, φ, hφ, _⟩ := splitting_of_frame fr red rc hs he hnod hrank hex hp hw himp hopp
  exact ⟨φ, hφ, fun ψ hψ => IsSplitting.unique red hψ hφ⟩

/-- The canonical Theorem A multiplicative splitting `φ : G.FirstExt ≃ₐ[K] G.T` over an
algebraically closed field of characteristic two. -/
def canonicalSplittingAlgClosed (red : G.Reductive) : G.FirstExt ≃ₐ[K] G.T :=
  (existsUnique_splitting_algClosed red).choose

theorem canonicalSplittingAlgClosed_spec (red : G.Reductive) :
    IsSplitting G red (canonicalSplittingAlgClosed red) :=
  (existsUnique_splitting_algClosed red).choose_spec.1

theorem canonicalSplittingAlgClosed_unique (red : G.Reductive)
    {φ : G.FirstExt ≃ₐ[K] G.T} (hφ : IsSplitting G red φ) :
    φ = canonicalSplittingAlgClosed red :=
  (existsUnique_splitting_algClosed red).choose_spec.2 φ hφ

/-- **Unconditional constant extended Rees theorem (`eq:constant`)** over every algebraically
closed field `K` of characteristic two:
`Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees`. -/
def constantReesEquiv_algClosed (red : G.Reductive) :
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  (canonicalSplittingAlgClosed_spec red).constantReesEquiv

/-- Characterization of the unique splitting by the orbit formula `e_{y_*} (φ x) = e_X x`
(`eq:splitting`). -/
theorem canonicalSplittingAlgClosed_orbit_formula {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    (fr : NCompatFrame p) (red : G.Reductive) (rc : d.CascadeParameters)
    (hs : p.RootSpaces) (he : ∀ i, p.member i = rc.root i)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hp : d.PositiveHeights)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (hopp : ∀ g, g ∈ F.plus ↔ p.n⁻¹ * g * p.n ∈ F.minus) :
    let pStar := fr.toRootGroups hs hnod hrank
    let hstr := hs.support.strong p
    let y := yStar hex hp pStar
    let X := (p.curve hstr).tangent
    let hy : y ^ 2 = 1 := yStar_sq_one fr hs hnod hrank hex hp hw
    let hX : G.rsq X = 0 := (p.curve hstr).tangent_rsq
    ∀ x : G.FirstExt,
      (G.involutionAction red.smooth).pullOrbit (involutionEval y hy) red.tateEvaluation.toAlgHom
        (canonicalSplittingAlgClosed red x) =
      (G.coneAction red.smooth).pullOrbit (coneEval X hX) red.extEvaluation.toAlgHom x := by
  obtain ⟨_, φ, hφ, horb⟩ := splitting_of_frame fr red rc hs he hnod hrank hex hp hw himp hopp
  rw [← canonicalSplittingAlgClosed_unique red hφ]
  exact horb

end AlgClosedExistence

/-! ### Part 3: Compatibility with isomorphisms, central isogenies, and Levi subgroups -/

section Compatibility

section IsoCompat

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {H : AffineGroup K B}

/-- Transport an `IsSplitting` across a reductive group isomorphism `(f, g)`. -/
def transportSplitting
    (f : G.Hom H) (g : H.Hom G)
    (hfg : ∀ b : B, g.pull (f.pull b) = b) (hgf : ∀ a : A, f.pull (g.pull a) = a)
    (φG : G.FirstExt ≃ₐ[K] G.T) : H.FirstExt ≃ₐ[K] H.T :=
  have hcomp_fg : f.comp g = Hom.id H := by apply Hom.ext; apply AlgHom.ext; exact hfg
  have hcomp_gf : g.comp f = Hom.id G := by apply Hom.ext; apply AlgHom.ext; exact hgf
  have hpExt_fg : ∀ y : H.FirstExt, g.pullExt (f.pullExt y) = y := fun y => by
    have h := DFunLike.congr_fun (Hom.pullExt_comp f g) y
    rw [hcomp_fg, Hom.pullExt_id] at h
    exact h.symm
  have hpExt_gf : ∀ y : G.FirstExt, f.pullExt (g.pullExt y) = y := fun y => by
    have h := DFunLike.congr_fun (Hom.pullExt_comp g f) y
    rw [hcomp_gf, Hom.pullExt_id] at h
    exact h.symm
  have hpT_fg : ∀ t : H.T, g.pullT (f.pullT t) = t := fun t => by
    obtain ⟨a, rfl⟩ := Symbol.cls_surjective H.σ.toRingHom t
    exact congrArg (Symbol.cls H.σ.toRingHom) (Subtype.ext (hfg a.val))
  have hpT_gf : ∀ t : G.T, f.pullT (g.pullT t) = t := fun t => by
    obtain ⟨a, rfl⟩ := Symbol.cls_surjective G.σ.toRingHom t
    exact congrArg (Symbol.cls G.σ.toRingHom) (Subtype.ext (hgf a.val))
  let eExt : H.FirstExt ≃ₐ[K] G.FirstExt :=
    AlgEquiv.ofAlgHom f.pullExt g.pullExt (AlgHom.ext hpExt_gf) (AlgHom.ext hpExt_fg)
  let eT : H.T ≃ₐ[K] G.T :=
    AlgEquiv.ofAlgHom f.pullT g.pullT (AlgHom.ext hpT_gf) (AlgHom.ext hpT_fg)
  eExt.trans (φG.trans eT.symm)

theorem transportSplitting_isSplitting (redG : G.Reductive) (redH : H.Reductive)
    (f : G.Hom H) (g : H.Hom G)
    (hfg : ∀ b : B, g.pull (f.pull b) = b) (hgf : ∀ a : A, f.pull (g.pull a) = a)
    {φG : G.FirstExt ≃ₐ[K] G.T} (hφG : IsSplitting G redG φG) :
    IsSplitting H redH (transportSplitting f g hfg hgf φG) := by
  have hcomp_fg : f.comp g = Hom.id H := by apply Hom.ext; apply AlgHom.ext; exact hfg
  have hpExt_fg : ∀ y : H.FirstExt, g.pullExt (f.pullExt y) = y := fun y => by
    have h := DFunLike.congr_fun (Hom.pullExt_comp f g) y
    rw [hcomp_fg, Hom.pullExt_id] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · apply rationalIso_of_equivariant
    apply AlgebraAction.equivariant_action.mpr
    intro w y
    let wg : G.Dual := g.dual w
    have hwg : f.dual wg = w := by
      apply Dual.ext; intro b; exact congrArg w.lin (hfg b)
    have hExt_act : f.pullExt (H.extAction.rep.action w y) =
        G.extAction.rep.action wg (f.pullExt y) := by
      have h := (AlgebraAction.over_action.mp f.ext_over wg y).symm
      rwa [hwg] at h
    have hT_act : ∀ t : G.T,
        g.pullT (G.tateAction.rep.action wg t) = H.tateAction.rep.action w (g.pullT t) :=
      fun t => (AlgebraAction.over_action.mp g.tate_over w t).symm
    change H.tateAction.rep.action w (g.pullT (φG (f.pullExt y))) =
      g.pullT (φG (f.pullExt (H.extAction.rep.action w y)))
    rw [← hT_act, hExt_act]
    exact congrArg g.pullT
      (AlgebraAction.Equivariant.on_rep hφG.equivariant.forward wg (f.pullExt y))
  · intro q y hy
    have hyG : f.pullExt y ∈ G.FirstExtq q := by
      obtain ⟨b, rfl⟩ := H.barExt.surjective y
      rw [f.pullExt_barExt, AffineGroup.barExt_mem_iff]
      exact f.pullH_mem ((H.barExt_mem_iff q b).mp hy)
    obtain ⟨hFG, hsymG⟩ := hφG.lifts q (f.pullExt y) hyG
    have hFH : transportSplitting f g hfg hgf φG y ∈ H.F q := g.pullT_mem hFG
    refine ⟨hFH, ?_⟩
    have hnat := (Direct.natural redH redG g (Direct.maps redH) (Direct.maps redG)).symbol
      (G.orderTerm (q : ℤ) (φG (f.pullExt y)) ((G.orderAt_nat q).symm ▸ hFG))
    rw [hsymG, hpExt_fg] at hnat
    have hterm : g.pullOrderSum
        (G.orderTerm (q : ℤ) (φG (f.pullExt y)) ((G.orderAt_nat q).symm ▸ hFG)) =
        H.orderTerm (q : ℤ) (transportSplitting f g hfg hgf φG y)
          ((H.orderAt_nat q).symm ▸ hFH) :=
      g.pullOrderSum_term (q : ℤ) (φG (f.pullExt y)) ((G.orderAt_nat q).symm ▸ hFG)
    rwa [hterm] at hnat

/-- **Compatibility with group isomorphisms (over EVERY char-2 field `K`)**:
for any mutually inverse reductive homomorphisms `f : G.Hom H` and `g : H.Hom G`,
the splitting commutes with pullback along `f`. -/
theorem splitting_commutes_iso (redG : G.Reductive) (redH : H.Reductive)
    (f : G.Hom H) (g : H.Hom G)
    (hfg : ∀ b : B, g.pull (f.pull b) = b) (hgf : ∀ a : A, f.pull (g.pull a) = a)
    {φG : G.FirstExt ≃ₐ[K] G.T} {φH : H.FirstExt ≃ₐ[K] H.T}
    (hφG : IsSplitting G redG φG) (hφH : IsSplitting H redH φH)
    (x : H.FirstExt) :
    f.pullT (φH x) = φG (f.pullExt x) := by
  have hpT_gf : ∀ t : G.T, f.pullT (g.pullT t) = t := fun t => by
    obtain ⟨a, rfl⟩ := Symbol.cls_surjective G.σ.toRingHom t
    exact congrArg (Symbol.cls G.σ.toRingHom) (Subtype.ext (hgf a.val))
  have heq : transportSplitting f g hfg hgf φG = φH :=
    IsSplitting.unique redH (transportSplitting_isSplitting redG redH f g hfg hgf hφG) hφH
  have h1 := congrArg (fun e : H.FirstExt ≃ₐ[K] H.T => f.pullT (e x)) heq
  simpa only [transportSplitting, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
    AlgEquiv.ofAlgHom_symm_apply, hpT_gf] using h1.symm

end IsoCompat

section CentralIsogenyCompat

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- **Equation `eq:induced-order` (`prop:centralimages`)**:
For any central isogeny `π : L.Hom G` between connected reductive groups, the order filtration
on `G.T` is induced from `L.T`: `π.pullT t ∈ L.F q ↔ t ∈ G.F q` for every `q : ℕ`. -/
theorem pullT_mem_F_iff_of_centralIsogeny (redL : L.Reductive) (redG : G.Reductive)
    {π : L.Hom G} (hπ : CentralIsogeny π) (q : ℕ) (t : G.T) :
    π.pullT t ∈ L.F q ↔ t ∈ G.F q := by
  constructor
  · intro hL
    induction q with
    | zero =>
      have h0 : G.F 0 = ⊤ := by
        rw [← G.orderAt_nat 0]
        exact (Direct.comparison redG).nonpositive 0 le_rfl
      rw [h0]; trivial
    | succ q ih =>
      have htq : t ∈ G.F q := ih (Filtration.down (W := L.F) (Nat.le_succ q) hL)
      have hterm_zero : L.orderTerm (q : ℤ) (π.pullT t)
          ((L.orderAt_nat q).symm ▸ π.pullT_mem htq) = 0 := by
        rw [L.orderTerm_zero_iff]
        rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, L.orderAt_nat]
        exact hL
      have hnat := (Direct.natural redL redG π (Direct.maps redL) (Direct.maps redG)).symbol
        (G.orderTerm (q : ℤ) t ((G.orderAt_nat q).symm ▸ htq))
      rw [π.pullOrderSum_term (q : ℤ) t ((G.orderAt_nat q).symm ▸ htq), hterm_zero, map_zero] at hnat
      have hsym0 : (Direct.maps redG).symbol
          (G.orderTerm (q : ℤ) t ((G.orderAt_nat q).symm ▸ htq)) = 0 :=
        hπ.pullExt_injective redL redG (hnat.symm.trans (map_zero π.pullExt).symm)
      have hg0 : G.orderTerm (q : ℤ) t ((G.orderAt_nat q).symm ▸ htq) = 0 :=
        (Direct.maps redG).symbol.injective (hsym0.trans (map_zero _).symm)
      have hm := (G.orderTerm_zero_iff (q : ℤ) t ((G.orderAt_nat q).symm ▸ htq)).mp hg0
      rwa [← Nat.cast_one (R := ℤ), ← Nat.cast_add, G.orderAt_nat] at hm
  · exact π.pullT_mem

/-- **Central-isogeny compatibility of the Theorem A splitting (`thm:main`, `cor:intrinsic`)**:
For every central isogeny `π : L.Hom G` between connected reductive groups over an algebraically
closed char-2 field `K`, the canonical splittings commute with pullback along `π`:
`π.pullT (φG x) = φL (π.pullExt x)` for all `x : G.FirstExt`. -/
theorem splitting_commutes_centralIsogeny (redL : L.Reductive) (redG : G.Reductive)
    {π : L.Hom G} (hπ : CentralIsogeny π)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG)
    (x : G.FirstExt) :
    π.pullT (φG x) = φL (π.pullExt x) := by
  -- Step 1: `φL` maps `π.pullExt.range` into `π.pullT.range` via `CentralImages.pull*_untwist_range`.
  have hmaps : ∀ y : G.FirstExt, ∃ t : G.T, π.pullT t = φL (π.pullExt y) := by
    intro y
    have hy_mem : Untwist.of K L.FirstExt (π.pullExt y) ∈
        π.kernelFixed (L.extUntwist redL.smooth) := by
      rw [← hπ.pullExt_untwist_range redL redG]
      exact ⟨Untwist.of K G.FirstExt y, rfl⟩
    have hratU : RationalIso (L.extUntwist redL.smooth) (L.tateUntwist redL.smooth)
        (Untwist.equiv φL) :=
      hφL.equivariant.untwist redL.smooth
        ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth))
        (L.tate_factors redL.smooth)
    have hphi_mem : Untwist.equiv φL (Untwist.of K L.FirstExt (π.pullExt y)) ∈
        π.kernelFixed (L.tateUntwist redL.smooth) :=
      (π.mem_kernelFixed_of_injective (Untwist.equiv φL).injective hratU.forward _).mp hy_mem
    rw [← hπ.pullT_untwist_range redL redG] at hphi_mem
    obtain ⟨ut, hut⟩ := hphi_mem
    exact ⟨Untwist.val ut, (Untwist.of K L.T).injective hut⟩
  choose ψ_fun hψ_eq using hmaps
  have hT_inj := hπ.pullT_injective redL redG
  have hE_inj := hπ.pullExt_injective redL redG
  let ψ₀ : G.FirstExt →ₐ[K] G.T :=
    { toFun := ψ_fun
      map_one' := hT_inj (by rw [hψ_eq, map_one, map_one, map_one])
      map_mul' := fun a b => hT_inj (by rw [hψ_eq, map_mul, map_mul, map_mul, hψ_eq, hψ_eq])
      map_zero' := hT_inj (by rw [hψ_eq, map_zero, map_zero, map_zero])
      map_add' := fun a b => hT_inj (by rw [hψ_eq, map_add, map_add, map_add, hψ_eq, hψ_eq])
      commutes' := fun c => hT_inj (by rw [hψ_eq, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]) }
  have hψ₀_apply : ∀ y : G.FirstExt, π.pullT (ψ₀ y) = φL (π.pullExt y) := hψ_eq
  have hψ₀_inj : Function.Injective ψ₀ := fun a b h =>
    hE_inj (φL.injective (by rw [← hψ₀_apply, ← hψ₀_apply]; exact congrArg π.pullT h))
  -- Step 2: `ψ₀` is surjective because `φL.symm` similarly maps `π.pullT.range` into `π.pullExt.range`.
  have hψ₀_surj : Function.Surjective ψ₀ := by
    intro t
    have ht_mem : Untwist.of K L.T (π.pullT t) ∈ π.kernelFixed (L.tateUntwist redL.smooth) := by
      rw [← hπ.pullT_untwist_range redL redG]
      exact ⟨Untwist.of K G.T t, rfl⟩
    have hratU : RationalIso (L.tateUntwist redL.smooth) (L.extUntwist redL.smooth)
        (Untwist.equiv φL.symm) :=
      hφL.equivariant.symm.untwist redL.smooth
        (L.tate_factors redL.smooth)
        ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth))
    have hinv_mem : Untwist.equiv φL.symm (Untwist.of K L.T (π.pullT t)) ∈
        π.kernelFixed (L.extUntwist redL.smooth) :=
      (π.mem_kernelFixed_of_injective (Untwist.equiv φL.symm).injective hratU.forward _).mp ht_mem
    rw [← hπ.pullExt_untwist_range redL redG] at hinv_mem
    obtain ⟨uy, huy⟩ := hinv_mem
    refine ⟨Untwist.val uy, hT_inj ?_⟩
    rw [hψ₀_apply]
    have h1 : π.pullExt (Untwist.val uy) = φL.symm (π.pullT t) :=
      (Untwist.of K L.FirstExt).injective huy
    rw [h1, AlgEquiv.apply_symm_apply]
  let ψ : G.FirstExt ≃ₐ[K] G.T := AlgEquiv.ofBijective ψ₀ ⟨hψ₀_inj, hψ₀_surj⟩
  have hψ_apply : ∀ y : G.FirstExt, π.pullT (ψ y) = φL (π.pullExt y) := hψ_eq
  -- Step 3: Verify `IsSplitting G redG ψ`!
  have hψ : IsSplitting G redG ψ := by
    refine ⟨?_, ?_⟩
    · apply rationalIso_of_points (G.separating_of_smooth redG.smooth)
      intro g y
      obtain ⟨gL, rfl⟩ := hπ.point_surjective g
      apply hT_inj
      have hdual : π.dual (L.pointDual gL) = G.pointDual (π.point gL) := by
        apply Dual.ext; intro b; exact (Hom.point_eval π gL b).symm
      have hactT : π.pullT (G.tateAction.act (π.point gL) (ψ y)) =
          L.tateAction.act gL (π.pullT (ψ y)) := by
        rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
        have h := (AlgebraAction.over_action.mp π.tate_over (L.pointDual gL) (ψ y)).symm
        rwa [hdual] at h
      have hactE : π.pullExt (G.extAction.act (π.point gL) y) =
          L.extAction.act gL (π.pullExt y) := by
        rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
        have h := (AlgebraAction.over_action.mp π.ext_over (L.pointDual gL) y).symm
        rwa [hdual] at h
      rw [hactT, hψ_apply, hψ_apply, hactE, hφL.equivariant.act gL (π.pullExt y)]
    · intro q y hy
      have hyL : π.pullExt y ∈ L.FirstExtq q := by
        obtain ⟨b, rfl⟩ := G.barExt.surjective y
        rw [π.pullExt_barExt, AffineGroup.barExt_mem_iff]
        exact π.pullH_mem ((G.barExt_mem_iff q b).mp hy)
      obtain ⟨hFL, hsymL⟩ := hφL.lifts q (π.pullExt y) hyL
      have hFG : ψ y ∈ G.F q :=
        (pullT_mem_F_iff_of_centralIsogeny redL redG hπ q (ψ y)).mp (by rw [hψ_apply]; exact hFL)
      refine ⟨hFG, ?_⟩
      apply hE_inj
      have hnat := (Direct.natural redL redG π (Direct.maps redL) (Direct.maps redG)).symbol
        (G.orderTerm (q : ℤ) (ψ y) ((G.orderAt_nat q).symm ▸ hFG))
      rw [← hnat, π.pullOrderSum_term (q : ℤ) (ψ y) ((G.orderAt_nat q).symm ▸ hFG)]
      have hcongr : L.orderTerm (q : ℤ) (π.pullT (ψ y)) ((L.orderAt_nat q).symm ▸ π.pullT_mem hFG) =
          L.orderTerm (q : ℤ) (φL (π.pullExt y)) ((L.orderAt_nat q).symm ▸ hFL) :=
        L.orderTerm_congr (hψ_apply y)
      rw [hcongr]
      exact hsymL
  -- Step 4: By uniqueness (`Rigidity.IsSplitting.unique`), `ψ = φG`!
  have hEq : ψ = φG := IsSplitting.unique redG hψ hφG
  rw [← hEq]
  exact hψ_eq x

/-- Central-isogeny compatibility over **every char-2 field `K`** whenever `π` becomes a
central isogeny after extending scalars to `AlgebraicClosure K`. -/
theorem splitting_commutes_centralIsogeny_general {K₀ A₀ B₀ : Type} [Field K₀] [CharP K₀ 2]
    [CommRing A₀] [Algebra K₀ A₀] [Algebra.FiniteType K₀ A₀]
    [CommRing B₀] [Algebra K₀ B₀] [Algebra.FiniteType K₀ B₀]
    {L₀ : AffineGroup K₀ A₀} {G₀ : AffineGroup K₀ B₀}
    (redL : L₀.Reductive) (redG : G₀.Reductive) {π : L₀.Hom G₀}
    (hπ_ext : CentralIsogeny (π.scalarExtension (AlgebraicClosure K₀)))
    {φL : L₀.FirstExt ≃ₐ[K₀] L₀.T} {φG : G₀.FirstExt ≃ₐ[K₀] G₀.T}
    (hφL : IsSplitting L₀ redL φL) (hφG : IsSplitting G₀ redG φG)
    (x : G₀.FirstExt) :
    π.pullT (φG x) = φL (π.pullExt x) := by
  let Lbar := AlgebraicClosure K₀
  apply (L₀.scalarT_extends Lbar).injective
  have h1 : L₀.scalarT Lbar (π.pullT (φG x)) =
      (π.scalarExtension Lbar).pullT (G₀.scalarT Lbar (φG x)) := by
    obtain ⟨a, ha⟩ := Symbol.cls_surjective G₀.σ.toRingHom (φG x)
    rw [← ha]
    rfl
  have h2 : L₀.scalarT Lbar (φL (π.pullExt x)) =
      extendSplitting Lbar φL (L₀.scalarExt Lbar (π.pullExt x)) :=
    (extendSplitting_scalar Lbar φL (π.pullExt x)).symm
  have h3 : L₀.scalarExt Lbar (π.pullExt x) =
      (π.scalarExtension Lbar).pullExt (G₀.scalarExt Lbar x) := by
    obtain ⟨b, rfl⟩ := G₀.barExt.surjective x
    rw [π.pullExt_barExt, L₀.scalarExt_bar, G₀.scalarExt_bar,
      (π.scalarExtension Lbar).pullExt_barExt]
    exact congrArg (L₀.extendField Lbar).barExt (π.scalarBarH_natural Lbar b).symm
  rw [h1, ← extendSplitting_scalar Lbar φG x, h2, h3]
  exact splitting_commutes_centralIsogeny (redL.extendField Lbar) (redG.extendField Lbar)
    hπ_ext (hφL.baseChange Lbar) (hφG.baseChange Lbar) (G₀.scalarExt Lbar x)

end CentralIsogenyCompat

section LeviCompat

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- Pushforward of an involution arc `c : L.Arc K` along a group homomorphism `ι : L.Hom G`. -/
def pushArc (ι : L.Hom G) (c : L.Arc K) : G.Arc K where
  family := c.family.comp ι.pull
  invariant b := by
    change c.family (ι.pull (G.σ b)) = c.family (ι.pull b)
    rw [ι.inv b]
    exact c.invariant (ι.pull b)
  center b hb := by
    have hmem : ι.pull b ∈ L.m := by
      have h1 := ι.pull_mem_pow (n := 1) (by rwa [pow_one])
      rwa [pow_one] at h1
    exact c.center (ι.pull b) hmem

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem pushArc_specialize (ι : L.Hom G) (c : L.Arc K) (t : K) :
    (pushArc ι c).specialize t = ι.point (c.specialize t) := by
  apply Point.ext; apply AlgHom.ext; intro b
  rw [Arc.specialize_eval, Hom.point_eval, Arc.specialize_eval]; rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem pushArc_tangent (ι : L.Hom G) (c : L.Arc K) :
    (pushArc ι c).tangent = ι.tangent c.tangent := by
  apply Subtype.ext; apply Dual.ext; intro b
  rw [Hom.tangent_apply, Arc.tangent_apply, Arc.tangent_apply]
  rfl

private theorem finset_sum_sq_char2_s {ι R : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) :
    (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_sq_char2_s, ih, Finset.sum_insert ha]

private theorem sum_coeff_s {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem comp_X_sq_coeff_four_s {R : Type*} [CommRing R] (P : R[X]) :
    (P.comp (X ^ 2)).coeff 4 = P.coeff 2 := by
  conv_lhs => rw [P.as_sum_support]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k : ℕ, ((Polynomial.monomial k (P.coeff k)).comp (X ^ 2)).coeff 4 =
      if k = 2 then P.coeff k else 0 := by
    intro k
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hk : k = 2
    · rw [ite_eq_left (by omega), ite_eq_left hk, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right hk, mul_zero]
  simp_rw [hterm]
  by_cases h2 : 2 ∈ P.support
  · rw [Finset.sum_eq_single 2]
    · rw [ite_eq_left rfl]
    · intro k _ hk; exact ite_eq_right hk
    · intro hnot; exact (hnot h2).elim
  · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun h => h2 (by subst h; exact hk)))]
    exact (Polynomial.notMem_support_iff.mp h2).symm

/-- **Levi-subgroup compatibility of the Theorem A splitting (`thm:main`, `baseline/cohomology.tex`
L1693–1696)**:
If `ι : L.Hom G` is a Levi subgroup inclusion — characterized by injective differential `ι.tangent`
and a central subset `S ⊆ Z(L(K))` (such as the connected central torus of the Levi) whose fixed
Lie subalgebra in `G.lie` equals `im(ι.tangent)` — then the canonical splittings commute with
restriction to `L`:
`ι.pullT (φG x) = φL (ι.pullExt x)` for all `x : G.FirstExt`. -/
theorem splitting_commutes_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι_inj : Function.Injective ι.tangent)
    (S : Set (L.Point K)) (hS_cent : ∀ s ∈ S, ∀ x : L.Point K, s * x = x * s)
    (hS_lie : ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) → ∃ w : L.lie, ι.tangent w = v)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG)
    (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) := by
  let := redL.domain
  let := redG.domain
  -- Set up cascade data on `L`.
  obtain ⟨r, ⟨p0⟩⟩ := L.scheme_pair_exists redL
  let F := p0.flag redL
  obtain ⟨d⟩ := p0.has_data redL
  obtain ⟨hrank, hnod⟩ := root_structure K L redL F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist redL
  obtain ⟨p, hs, he⟩ := rc.extend redL
  let hstr := hs.support.strong p
  obtain ⟨hn_eq, _, _⟩ := rc.realizes he
  have hex : d.Expansion := p.expansion (hs.longest hrank.central)
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have hdil : (p.curve hstr).Dilates d := hstr.dilates (hs.lattice hrank.central) hw
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstr.n_inv]; exact inv_mul_cancel _
  have hn : p.n ^ 2 = 1 := by rw [sq]; exact hn2
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  obtain ⟨hn_rc, _, _, horbL⟩ := (d.orbits redL).manuscript rc
  -- Evaluate `φG` at `ι(p.n)` to obtain `vG ∈ G.lie` fixed by `ι(S)`, hence `vG = ι.tangent vL`.
  have hnG : (ι.point p.n) ^ 2 = 1 := by rw [← map_pow, hn, map_one]
  let vG := (conePointOfSplitting redG φG (ι.point p.n) hnG).1
  have hvG_rsq : G.rsq vG = 0 := (conePointOfSplitting redG φG (ι.point p.n) hnG).2
  have hvG_S : ∀ s ∈ S, localAd (ι.point s) vG = vG := fun s hsS =>
    conePointOfSplitting_fixed redG hφG.equivariant hnG (by
      rw [← map_mul, hS_cent s hsS p.n, map_mul, mul_inv_cancel_right])
  obtain ⟨vL, hvL_eq⟩ := hS_lie vG hvG_S
  have hvL_rsq : L.rsq vL = 0 := hι_inj (by
    rw [map_zero]
    exact (ι.tangent_sq vL).trans (by change G.rsq (ι.tangent vL) = 0; rw [hvL_eq, hvG_rsq]))
  have hvL_fix : ∀ g : L.Point K, g * p.n * g⁻¹ = p.n → localAd g vL = vL := fun g hg => by
    apply hι_inj
    rw [← ι.tangent_localAd redL.smooth g vL, hvL_eq]
    exact conePointOfSplitting_fixed redG hφG.equivariant hnG (by
      rw [← map_mul, ← map_inv, ← map_mul, hg])
  -- Compute `η`-weight `-2` components of `wL := localAd (p.upperProduct 1) vL` via `pushArc ι cL`.
  let cL := p.curve hstr
  let cG := pushArc ι cL
  let wL := localAd (p.upperProduct 1) vL
  have hcL1 : cL.specialize 1 = p.upperProduct 1 * p.n * (p.upperProduct 1)⁻¹ := by
    rw [p.curve_at hstr 1, hstr.gauss, hstr.upper_inv 1]
  have hcL_inv : ∀ t : K, (cL.specialize t) ^ 2 = 1 := fun t => by
    rw [sq, ← inv_mul_cancel (cL.specialize t), cL.specialize_inv t]
  have hcG_inv : ∀ t : K, (cG.specialize t) ^ 2 = 1 := fun t => by
    rw [pushArc_specialize, ← map_pow, hcL_inv t, map_one]
  let SL := d.adSplit.support wL
  have hwL_deg2 : ∑ μ ∈ SL.filter (fun μ => d.degree μ = -2), d.weightProj μ wL = cL.tangent := by
    apply hι_inj
    apply G.lieBasis.ext_elem
    intro i
    rw [← G.coordLift_apply, ← G.coordLift_apply]
    apply frobenius_inj K 2
    simp only [frobenius_def]
    let a_i : G.FirstExt := G.extComparison.symm (Vertex.squareClass G.polyD i)
    have ha_i_deg : a_i ∈ G.FirstExtq 2 := by
      have hsq_deg : Vertex.squareClass G.polyD i ∈
          G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K 2) := by
        refine ⟨⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩, ?_, rfl⟩
        change MvPolynomial.X i ^ 2 ∈ MvPolynomial.homogeneousSubmodule G.Index K 2
        rw [sq]
        exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X K i)
          (MvPolynomial.isHomogeneous_X K i)
      have ha_bar : a_i = G.barExt (G.comparison.symm (Vertex.squareClass G.polyD i)) := by
        apply G.extComparison.injective
        simp only [a_i, AffineGroup.extComparison, AlgEquiv.trans_apply,
          AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
      rw [ha_bar, G.barExt_mem_iff, ← G.comparison_mem_iff, AlgEquiv.apply_symm_apply]
      exact hsq_deg
    let P : K[X] := cG.evaluate (φG a_i)
    have hP_coeff2 : P.coeff 2 = ((ι.tangent cL.tangent).val.lin (G.coordLift i)) ^ 2 := by
      have hF2 : φG a_i ∈ G.F 2 := hφG.mem_F ha_i_deg
      obtain ⟨f_rep, hf_pow2, hf_cls⟩ := Symbol.mem_F.mp hF2
      have hP_eq : P = cG.family f_rep.val := by
        dsimp only [P]; rw [← hf_cls]; rfl
      rw [hP_eq, ← cG.evalH_initial redG.smooth f_rep hf_pow2]
      have hsym : G.barExt (G.initialClass redG.smooth f_rep hf_pow2) = a_i := by
        rw [← redG.orderSumSymbol_initial f_rep hf_pow2]
        have hrep : G.orderRepresentative f_rep hf_pow2 =
            G.orderTerm (2 : ℤ) (φG a_i) ((G.orderAt_nat 2).symm ▸ hF2) :=
          G.orderTerm_congr hf_cls
        rw [hrep]
        exact hφG.symbol_apply ha_i_deg
      have hcv : cG.coneVelocity (G.evalH (G.initialClass redG.smooth f_rep hf_pow2)) =
          cG.polyEv (Vertex.squareClass G.polyD i) := by
        rw [G.evalH_compare]
        have hcomp : G.comparison (G.initialClass redG.smooth f_rep hf_pow2) =
            Vertex.squareClass G.polyD i := by
          have := congrArg G.extComparison hsym
          simpa only [a_i, AffineGroup.extComparison, AlgEquiv.trans_apply,
            AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply] using this
        rw [hcomp]; rfl
      rw [hcv, cG.polyEv_square i, ← pushArc_tangent ι cL]
      congr 1
      exact (cG.tangent_apply (G.coordLift i)).symm
    have hP_eval : ∀ t : K,
        P.eval t = ((conePointOfSplitting redG φG (cG.specialize t) (hcG_inv t)).1.val.lin
          (G.coordLift i)) ^ 2 := by
      intro t
      obtain ⟨b, hb⟩ := Symbol.cls_surjective G.σ.toRingHom (φG a_i)
      have h1 : P.eval t = (cG.specialize t).eval b.val := by
        dsimp only [P]; rw [← hb]
        change (cG.family b.val).eval t = _
        exact (cG.specialize_eval t b.val).symm
      rw [h1, ← involutionEval_restrict (cG.specialize t) (hcG_inv t) b.val]
      have h2 : (redG.tateEvaluation (Symbol.cls G.σ.toRingHom b)).val =
          Inversion.restrict G.σ b.val := redG.tateEvaluation_fixed b
      rw [← h2, hb, ← conePointOfSplitting_eval redG φG (cG.specialize t) (hcG_inv t) a_i]
      have h3 : (redG.extEvaluation a_i).val = G.polyD.restrict (MvPolynomial.X i ^ 2) :=
        redG.extEvaluation_cycle ⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩
      rw [h3, coneEval_poly, map_pow]
      congr 1
      rw [Restricted.atVector_X]
      exact (G.coordLift_apply _ i).symm
    let M : ℕ := SL.sup (fun μ => (d.degree μ).toNat) + 4
    have hM_ge : ∀ μ ∈ SL, 0 ≤ 2 * (M : ℤ) - 2 * d.degree μ := fun μ hμ => by
      have hle : (d.degree μ).toNat ≤ SL.sup (fun μ => (d.degree μ).toNat) :=
        Finset.le_sup (f := fun μ => (d.degree μ).toNat) hμ
      omega
    let Q_L : K[X] := ∑ μ ∈ SL,
      Polynomial.monomial (2 * (M : ℤ) - 2 * d.degree μ).toNat
        (((ι.tangent (d.weightProj μ wL)).val.lin (G.coordLift i)) ^ 2)
    let Q_R : K[X] := X ^ (2 * M) * P.comp (X ^ 2)
    have hQ_eq : Q_L = Q_R := by
      apply poly_units_ext
      intro z
      have hcz2 : cG.specialize ((z : K) ^ 2) =
          ι.point ((F.T.τ (cocharacter d.η z))⁻¹ * p.upperProduct 1) * ι.point p.n *
            (ι.point ((F.T.τ (cocharacter d.η z))⁻¹ * p.upperProduct 1))⁻¹ := by
        rw [pushArc_specialize]
        have hcL_z2 : cL.specialize ((z : K) ^ 2) =
            (F.T.τ (cocharacter d.η z))⁻¹ * cL.specialize 1 * F.T.τ (cocharacter d.η z) := by
          simpa only [mul_one] using (hdil z 1).symm
        rw [hcL_z2, hcL1, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
          map_mul, map_inv, mul_inv_rev, inv_inv]
        group
      have hψz : (conePointOfSplitting redG φG (cG.specialize ((z : K) ^ 2)) (hcG_inv _)).1 =
          ι.tangent (localAd (F.T.τ (cocharacter d.η z))⁻¹ wL) := by
        have h1 := conePointOfSplitting_equivariant redG hφG.equivariant
          (ι.point ((F.T.τ (cocharacter d.η z))⁻¹ * p.upperProduct 1)) (ι.point p.n) hnG
        have h2 := congrArg Subtype.val (conePointOfSplitting_congr redG φG hcz2 (hcG_inv _)
          (conj_sq_one_s hnG))
        rw [h2, h1]
        change localAd (ι.point ((F.T.τ (cocharacter d.η z))⁻¹ * p.upperProduct 1)) vG = _
        rw [← hvL_eq, ι.tangent_localAd redL.smooth, localAd_mul]
      have hQR : Q_R.eval (z : K) =
          (z : K) ^ (2 * M) *
            ((ι.tangent (localAd (F.T.τ (cocharacter d.η z))⁻¹ wL)).val.lin (G.coordLift i)) ^ 2 := by
        dsimp only [Q_R]
        rw [eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X, hP_eval, hψz]
      have hQL : Q_L.eval (z : K) =
          (z : K) ^ (2 * M) *
            ((ι.tangent (localAd (F.T.τ (cocharacter d.η z))⁻¹ wL)).val.lin (G.coordLift i)) ^ 2 := by
        have hdecomp : localAd (F.T.τ (cocharacter d.η z))⁻¹ wL =
            ∑ μ ∈ SL, (↑(z ^ (-d.degree μ)) : K) • d.weightProj μ wL := by
          conv_lhs => rw [← d.adSplit.sum_proj wL, map_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hwμ := d.adEig.mp (d.adSplit.weight_proj μ wL)
          rw [← map_inv, hwμ, character_inv, character_pair, zpow_neg]
          rfl
        have hlin : (ι.tangent (localAd (F.T.τ (cocharacter d.η z))⁻¹ wL)).val.lin (G.coordLift i) =
            ∑ μ ∈ SL, (↑(z ^ (-d.degree μ)) : K) *
              (ι.tangent (d.weightProj μ wL)).val.lin (G.coordLift i) := by
          rw [hdecomp, map_sum]
          change (G.jetCovector (G.coordLift i)) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul]; rfl
        rw [hlin, finset_sum_sq_char2_s, Finset.mul_sum]
        dsimp only [Q_L]
        rw [show eval (z : K) _ = Polynomial.evalRingHom (z : K) _ from rfl, map_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        change eval (z : K) _ = _
        rw [eval_monomial, mul_pow, ← mul_assoc,
          mul_comm _ (((ι.tangent (d.weightProj μ wL)).val.lin (G.coordLift i)) ^ 2)]
        have hzpow : (z : K) ^ (2 * (M : ℤ) - 2 * d.degree μ).toNat =
            (z : K) ^ (2 * M) * (↑(z ^ (-d.degree μ)) : K) ^ 2 := by
          have hz_eq : z ^ (2 * (M : ℤ) - 2 * d.degree μ).toNat =
              z ^ (2 * M) * (z ^ (-d.degree μ)) ^ 2 := by
            rw [← zpow_natCast z, Int.toNat_of_nonneg (hM_ge μ hμ), ← zpow_natCast z (2 * M),
              ← zpow_natCast (z ^ (-d.degree μ)) 2, ← zpow_mul, ← zpow_add]
            congr 1; push_cast; ring
          have hv := congrArg (fun u : Kˣ => (u : K)) hz_eq
          simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hv
        rw [hzpow, mul_comm]
      exact hQL.trans hQR.symm
    have hcoeff := congrArg (fun q : K[X] => q.coeff (2 * M + 4)) hQ_eq
    have hR_c : Q_R.coeff (2 * M + 4) = P.coeff 2 := by
      dsimp only [Q_R]
      rw [show 2 * M + 4 = 4 + 2 * M by omega, Polynomial.coeff_X_pow_mul, comp_X_sq_coeff_four_s]
    have hL_c : Q_L.coeff (2 * M + 4) =
        ((ι.tangent (∑ μ ∈ SL.filter (fun μ => d.degree μ = -2), d.weightProj μ wL)).val.lin
          (G.coordLift i)) ^ 2 := by
      have hlin : (ι.tangent (∑ μ ∈ SL.filter (fun μ => d.degree μ = -2), d.weightProj μ wL)).val.lin
          (G.coordLift i) =
          ∑ μ ∈ SL.filter (fun μ => d.degree μ = -2),
            (ι.tangent (d.weightProj μ wL)).val.lin (G.coordLift i) := by
        rw [map_sum]
        change (G.jetCovector (G.coordLift i)) _ = _
        rw [map_sum]; rfl
      rw [hlin, finset_sum_sq_char2_s]
      dsimp only [Q_L]
      rw [sum_coeff_s, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      have hiff : (2 * (M : ℤ) - 2 * d.degree μ).toNat = 2 * M + 4 ↔ d.degree μ = -2 := by
        have hnn := hM_ge μ hμ
        omega
      by_cases h : d.degree μ = -2
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun he => h (hiff.mp he)), ite_eq_right h]
    rw [hL_c, hR_c, hP_coeff2] at hcoeff
    exact hcoeff
  -- Extract individual weight `-2` components of `wL` and apply `Rigidity.rigidity_at_n` on `L`!
  have hwL_proj : ∀ γ : F.P, d.degree γ = -2 → d.weightProj γ wL = d.weightProj γ cL.tangent := by
    intro γ hγ_deg
    have hproj := congrArg (d.weightProj γ) hwL_deg2
    rw [map_sum] at hproj
    by_cases hγS : γ ∈ SL.filter (fun μ => d.degree μ = -2)
    · rw [Finset.sum_eq_single γ] at hproj
      · have hsame := d.weightProj_same (d.adEig.mp (d.adSplit.weight_proj γ wL))
        have hproj_eq : d.adSplit.proj γ wL = d.weightProj γ wL := rfl
        rw [hproj_eq] at hsame
        rwa [hsame] at hproj
      · intro μ _ hμγ
        exact d.weightProj_other hμγ.symm (d.adEig.mp (d.adSplit.weight_proj μ wL))
      · intro hnot; exact (hnot hγS).elim
    · have hγ_notS : γ ∉ SL := fun h => hγS (Finset.mem_filter.mpr ⟨h, hγ_deg⟩)
      have hw0 : d.weightProj γ wL = 0 := by
        conv_lhs => rw [← d.adSplit.sum_proj wL, map_sum]
        refine Finset.sum_eq_zero fun μ hμ => ?_
        exact d.weightProj_other (fun h => hγ_notS (h ▸ hμ))
          (d.adEig.mp (d.adSplit.weight_proj μ wL))
      rw [hw0]
      have h0 : ∑ μ ∈ SL.filter (fun μ => d.degree μ = -2),
          d.weightProj γ (d.weightProj μ wL) = 0 :=
        Finset.sum_eq_zero fun μ hμ =>
          d.weightProj_other (fun h => hγS (by subst h; exact hμ))
            (d.adEig.mp (d.adSplit.weight_proj μ wL))
      rwa [h0] at hproj
  have hvL_eq_phiL : vL = (conePointOfSplitting redL φL p.n hn).1 := by
    apply rigidity_at_n redL hs.support hnod hrank hex hw p hn2 himp
      hvL_rsq (conePointOfSplitting redL φL p.n hn).2 hvL_fix
      (fun g hg => conePointOfSplitting_fixed redL hφL.equivariant hn hg)
    intro γ _ hdeg
    rw [hwL_proj γ hdeg, splitting_weightNeg2_eq_X redL p hstr hdil hn hφL γ hdeg]
  -- Finally compare `ι.pullT (φG x)` and `φL (ι.pullExt x)` along the dense orbit `L · p.n`!
  have hgroup_pL : (L.involutionAction redL.smooth).OrbitRow (involutionEval p.n hn)
      redL.tateEvaluation.toAlgHom F d.D := by
    have heq : involutionEval p.n hn = involutionEval rc.n hn_rc := by
      apply AlgHom.ext; intro b
      obtain ⟨a, rfl⟩ := Inversion.restrict_surjective L.σ b
      rw [involutionEval_restrict, involutionEval_restrict, hn_eq]
    rw [heq]; exact horbL.group
  apply hgroup_pL.algebra_embedding
  apply L.separating_of_smooth redL.smooth
  intro g
  have hL_eval : ∀ t : L.T,
      g.eval ((L.involutionAction redL.smooth).pullOrbit (involutionEval p.n hn)
        redL.tateEvaluation.toAlgHom t) =
      involutionEval (g * p.n * g⁻¹) (conj_sq_one_s hn) (redL.tateEvaluation t).val := by
    intro t
    obtain ⟨b, rfl⟩ := Symbol.cls_surjective L.σ.toRingHom t
    rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom, redL.tateEvaluation_fixed]
    have horb := DFunLike.congr_fun (involution_orbit_test p.n hn redL.smooth g) b.val
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at horb
    rw [horb, base_ground, involutionEval_restrict]
  rw [hL_eval (ι.pullT (φG x)), hL_eval (φL (ι.pullExt x))]
  -- RHS: evaluate via `conePointOfSplitting` on `L`.
  have hrhs : involutionEval (g * p.n * g⁻¹) (conj_sq_one_s hn)
      (redL.tateEvaluation (φL (ι.pullExt x))).val =
      coneEval (localAd g vL) (by rw [localAd_sq, hvL_rsq, map_zero])
        (redL.extEvaluation (ι.pullExt x)).val := by
    rw [← conePointOfSplitting_eval redL φL (g * p.n * g⁻¹) (conj_sq_one_s hn) (ι.pullExt x)]
    have heq := conePointOfSplitting_equivariant redL hφL.equivariant g p.n hn
    rw [← hvL_eq_phiL] at heq
    have hce : coneEval (conePointOfSplitting redL φL (g * p.n * g⁻¹) (conj_sq_one_s hn)).1
        (conePointOfSplitting redL φL (g * p.n * g⁻¹) (conj_sq_one_s hn)).2 =
        coneEval (localAd g vL) (by rw [localAd_sq, hvL_rsq, map_zero]) := by
      apply AlgHom.ext; intro b
      obtain ⟨qpoly, rfl⟩ := L.polyD.restrict_surjective b
      rw [coneEval_poly, coneEval_poly, heq]
    exact DFunLike.congr_fun hce _
  -- LHS: use `redL.tateEvaluation_natural redG ι` and `conePointOfSplitting` on `G`.
  have hlhs : involutionEval (g * p.n * g⁻¹) (conj_sq_one_s hn)
      (redL.tateEvaluation (ι.pullT (φG x))).val =
      coneEval (localAd (ι.point g) vG) (by rw [localAd_sq, hvG_rsq, map_zero])
        (redG.extEvaluation x).val := by
    rw [redL.tateEvaluation_natural redG ι (φG x)]
    obtain ⟨b, hb⟩ := Inversion.restrict_surjective G.σ (redG.tateEvaluation (φG x)).val
    have hpullI : (ι.pullIFirst redL.smooth redG.smooth (redG.tateEvaluation (φG x))).val =
        ι.pullI (redG.tateEvaluation (φG x)).val := rfl
    rw [hpullI, ← hb, Hom.pullI_restrict, involutionEval_restrict, ← Hom.point_eval,
      map_mul, map_mul, map_inv, ← involutionEval_restrict _ (conj_sq_one_s hnG) b, hb,
      ← conePointOfSplitting_eval redG φG (ι.point g * ι.point p.n * (ι.point g)⁻¹)
        (conj_sq_one_s hnG) x]
    have heq := conePointOfSplitting_equivariant redG hφG.equivariant (ι.point g) (ι.point p.n) hnG
    have hce : coneEval (conePointOfSplitting redG φG
          (ι.point g * ι.point p.n * (ι.point g)⁻¹) (conj_sq_one_s hnG)).1
        (conePointOfSplitting redG φG
          (ι.point g * ι.point p.n * (ι.point g)⁻¹) (conj_sq_one_s hnG)).2 =
        coneEval (localAd (ι.point g) vG) (by rw [localAd_sq, hvG_rsq, map_zero]) := by
      apply AlgHom.ext; intro q
      obtain ⟨qpoly, rfl⟩ := G.polyD.restrict_surjective q
      rw [coneEval_poly, coneEval_poly, heq]
    exact DFunLike.congr_fun hce _
  -- Match LHS and RHS via `redL.extEvaluation_natural redG ι` and `ι.tangent_localAd`!
  rw [hlhs, hrhs, redL.extEvaluation_natural redG ι x]
  obtain ⟨qpoly, hq⟩ := G.polyD.restrict_surjective (redG.extEvaluation x).val
  have hpullN : (ι.pullNFirst redL.smooth redG.smooth (redG.extEvaluation x)).val =
      ι.pullN (redG.extEvaluation x).val := rfl
  rw [hpullN, ← hq, Hom.pullN_restrict, coneEval_poly, coneEval_poly]
  have hpq : L.model.atVector (localAd g vL) (ι.pullQ qpoly) =
      G.model.atVector (ι.tangent (localAd g vL)) qpoly :=
    L.model.law.pull_eval G.model.law ι.tangent (localAd g vL) qpoly
  rw [hpq, ← ι.tangent_localAd redL.smooth g vL, hvL_eq]

end LeviCompat

end Compatibility

/-! ### Part 4: Galois descent and arbitrary ground fields (`cor:field`) -/

section GaloisDescent

variable {K L A : Type} [Field K] [CharP K 2] [Field L] [CharP L 2] [Algebra K L]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- Transport an element of a scalar-extended algebra along a field automorphism `σ : L ≃ₐ[K] L`. -/
def galoisAct {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) : N ≃+* N :=
  h.equiv.symm.toRingEquiv.trans
    ((Algebra.TensorProduct.congr σ (AlgEquiv.refl : M ≃ₐ[K] M)).toRingEquiv.trans
      h.equiv.toRingEquiv)

omit [CharP K 2] [CharP L 2] in
theorem galoisAct_apply_smul {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) (c : L) (m : M) :
    galoisAct h σ (c • i m) = σ c • i m := by
  unfold galoisAct
  simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
  rw [← h.equiv_tmul, AlgEquiv.symm_apply_apply]
  change h.equiv (σ c ⊗ₜ[K] m) = σ c • i m
  exact h.equiv_tmul (σ c) m

omit [CharP K 2] [CharP L 2] in
theorem galoisAct_apply_i {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) (m : M) :
    galoisAct h σ (i m) = i m := by
  simpa only [one_smul, map_one] using galoisAct_apply_smul h σ 1 m

omit [CharP K 2] [CharP L 2] in
theorem galoisAct_smul {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) (c : L) (x : N) :
    galoisAct h σ (c • x) = σ c • galoisAct h σ x := by
  obtain ⟨s, hs⟩ := h.expand x
  rw [← hs, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, galoisAct_apply_smul, galoisAct_apply_smul, map_mul, smul_smul]

omit [CharP K 2] [CharP L 2] in
theorem galoisAct_symm {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) :
    (galoisAct h σ).symm = galoisAct h σ.symm := by
  apply RingEquiv.ext; intro x
  obtain ⟨s, hs⟩ := h.expand x
  rw [← hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply (galoisAct h σ).injective
  rw [RingEquiv.apply_symm_apply, galoisAct_apply_smul, galoisAct_apply_smul,
    AlgEquiv.apply_symm_apply]

omit [CharP K 2] [CharP L 2] in
theorem galoisAct_part {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L) (u : L →ₗ[K] K) (x : N) :
    h.part u (galoisAct h σ x) = h.part (u.comp σ.toLinearMap) x := by
  obtain ⟨s, hs⟩ := h.expand x
  rw [← hs, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [galoisAct_apply_smul, h.part_smul, h.part_smul]
  rfl

/-- Twist a dual functional `v : (G.extendField L).Dual` by `σ : L ≃ₐ[K] L`. -/
def twistDual (G : AffineGroup K A) (σ : L ≃ₐ[K] L) (v : (G.extendField L).Dual) :
    (G.extendField L).Dual :=
  Dual.ofLin (G.extendField L)
    { toFun := fun x => σ (v.lin (galoisAct (Scalar.Extends.original K L A) σ.symm x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [galoisAct_smul, map_smul, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
        rfl }

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem lowerDual_twistDual (G : AffineGroup K A) (σ : L ≃ₐ[K] L)
    (u : L →ₗ[K] K) (v : (G.extendField L).Dual) :
    G.lowerDual L u (twistDual G σ v) = G.lowerDual L (u.comp σ.toLinearMap) v := by
  apply Dual.ext; intro a
  rw [G.lowerDual_apply, G.lowerDual_apply]
  change u (σ (v.lin (galoisAct (Scalar.Extends.original K L A) σ.symm
    ((Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toRingHom a)))) =
    u (σ (v.lin ((1 : L) ⊗ₜ[K] a)))
  rw [galoisAct_apply_i (Scalar.Extends.original K L A) σ.symm a]
  rfl

private theorem ringEquiv_map_sum {R S ι : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (s : Finset ι) (f : ι → R) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) :=
  map_sum e f s

private theorem galois_linear_comm {K L M N : Type} [Field K] [Field L] [Algebra K L]
    [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (h : Scalar.Extends K L i) (σ : L ≃ₐ[K] L)
    (f g : N →ₗ[L] N)
    (hbase : ∀ m : M, galoisAct h σ (f (i m)) = g (i m)) (y : N) :
    galoisAct h σ (f y) = g (galoisAct h σ y) := by
  obtain ⟨s, hs⟩ := h.expand y
  rw [← hs, map_sum, ringEquiv_map_sum, ringEquiv_map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, galoisAct_smul, galoisAct_apply_smul, map_smul, hbase]

private theorem scalarExt_part_mem_FirstExtq {G : AffineGroup K A}
    (q : ℕ) (u : L →ₗ[K] K) (z : (G.extendField L).FirstExt)
    (hz : z ∈ (G.extendField L).FirstExtq q) :
    (G.scalarExt_extends L).part u z ∈ G.FirstExtq q := by
  obtain ⟨h, rfl⟩ := (G.extendField L).barExt.surjective z
  have hh : h ∈ (G.extendField L).Hq q := ((G.extendField L).barExt_mem_iff q h).mp hz
  rw [G.scalarExt_part L u h, G.barExt_mem_iff]
  obtain ⟨s, hs⟩ := (G.scalarBarH_extends L).expand h
  have hcomp : Bar.component L (G.extendField L).Aug q h = h := Bar.component_same hh
  have hpart_eq : (G.scalarBarH_extends L).part u h =
      ∑ k ∈ s, u (Scalar.basis K L k) •
        Bar.component K G.Aug q
          ((G.scalarBarH_extends L).part ((Scalar.basis K L).coord k) h) := by
    conv_lhs => rw [← hcomp, ← hs]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, G.scalarBarH_component L q, (G.scalarBarH_extends L).part_smul]
  rw [hpart_eq]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Bar.component_mem K G.Aug _ q)

private theorem galoisAct_mem_FirstExtq {G : AffineGroup K A}
    (σ : L ≃ₐ[K] L) (q : ℕ) (y : (G.extendField L).FirstExt)
    (hy : y ∈ (G.extendField L).FirstExtq q) :
    galoisAct (G.scalarExt_extends L) σ y ∈ (G.extendField L).FirstExtq q := by
  set y' : (G.extendField L).FirstExt := galoisAct (G.scalarExt_extends L) σ y
  obtain ⟨s, hs⟩ := (G.scalarExt_extends L).expand y'
  have hmem_sum : (∑ k ∈ s, Scalar.basis K L k •
      G.scalarExt L ((G.scalarExt_extends L).part ((Scalar.basis K L).coord k) y')) ∈
      (G.extendField L).FirstExtq q := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have hpk : (G.scalarExt_extends L).part ((Scalar.basis K L).coord k) y' ∈ G.FirstExtq q := by
      dsimp only [y']
      rw [galoisAct_part]
      exact scalarExt_part_mem_FirstExtq q _ y hy
    obtain ⟨b, hb⟩ := G.barExt.surjective
      ((G.scalarExt_extends L).part ((Scalar.basis K L).coord k) y')
    rw [← hb, G.scalarExt_bar, AffineGroup.barExt_mem_iff]
    exact G.scalarBarH_degree L ((G.barExt_mem_iff q b).mp (hb.symm ▸ hpk))
  rwa [hs] at hmem_sum

private theorem galoisAct_symbol_comm {G : AffineGroup K A} (red : G.Reductive)
    (σ : L ≃ₐ[K] L) (q : ℕ) (zL : (G.extendField L).T) (hF_inv : zL ∈ (G.extendField L).F q) :
    ∃ hF_σ : galoisAct (G.scalarT_extends L) σ zL ∈ (G.extendField L).F q,
      (Direct.maps (red.extendField L)).symbol
        ((G.extendField L).orderTerm (q : ℤ) (galoisAct (G.scalarT_extends L) σ zL)
          (((G.extendField L).orderAt_nat q).symm ▸ hF_σ)) =
      galoisAct (G.scalarExt_extends L) σ
        ((Direct.maps (red.extendField L)).symbol
          ((G.extendField L).orderTerm (q : ℤ) zL
            (((G.extendField L).orderAt_nat q).symm ▸ hF_inv))) := by
  let τE := galoisAct (G.scalarExt_extends L) σ
  let τT := galoisAct (G.scalarT_extends L) σ
  let τO := galoisAct (G.scalarOrderSum_extends L) σ
  have hF_σ : τT zL ∈ (G.extendField L).F q := by
    rw [← G.scalarT_F L q, (G.scalarT_extends L).mem_map]
    intro u
    rw [galoisAct_part]
    exact (G.scalarT_extends L).part_mem _ (by rw [G.scalarT_F L q]; exact hF_inv)
  refine ⟨hF_σ, ?_⟩
  have hterm_comm : (G.extendField L).orderTerm (q : ℤ) (τT zL)
        (((G.extendField L).orderAt_nat q).symm ▸ hF_σ) =
      τO ((G.extendField L).orderTerm (q : ℤ) zL
        (((G.extendField L).orderAt_nat q).symm ▸ hF_inv)) := by
    obtain ⟨s, hs⟩ := (G.scalarT_extends L).expand zL
    let xk : Scalar.Idx K L → G.T := fun k =>
      (G.scalarT_extends L).part ((Scalar.basis K L).coord k) zL
    have hxk_F : ∀ k, xk k ∈ G.F q := fun k =>
      (G.scalarT_extends L).part_mem _ (by rw [G.scalarT_F L q]; exact hF_inv)
    have hxk_FL : ∀ k, G.scalarT L (xk k) ∈ (G.extendField L).F q := fun k => by
      rw [← G.scalarT_F L q]; exact Ideal.mem_map_of_mem _ (hxk_F k)
    have hterm_lin : ∀ (t : Finset (Scalar.Idx K L)) (c : Scalar.Idx K L → L)
        (ht : (∑ k ∈ t, c k • G.scalarT L (xk k)) ∈ (G.extendField L).F q),
        (G.extendField L).orderTerm (q : ℤ) (∑ k ∈ t, c k • G.scalarT L (xk k))
          (((G.extendField L).orderAt_nat q).symm ▸ ht) =
        ∑ k ∈ t, c k • G.scalarOrderSum L
          (G.orderTerm (q : ℤ) (xk k) ((G.orderAt_nat q).symm ▸ hxk_F k)) := by
      classical
      intro t c
      induction t using Finset.induction_on with
      | empty =>
        intro ht
        refine ((G.extendField L).orderTerm_congr (hy := Ideal.zero_mem _) Finset.sum_empty).trans ?_
        rw [((G.extendField L).orderTerm_zero_iff (q : ℤ) 0 (Ideal.zero_mem _)).mpr
          (Ideal.zero_mem _), Finset.sum_empty]
      | @insert k t hk ih =>
        intro ht
        have hk_mem : c k • G.scalarT L (xk k) ∈ (G.extendField L).F q := by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hxk_FL k)
        have ht_mem : (∑ j ∈ t, c j • G.scalarT L (xk j)) ∈ (G.extendField L).F q :=
          Ideal.sum_mem _ fun j _ => by
            rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hxk_FL j)
        refine ((G.extendField L).orderTerm_congr
          (hy := ((G.extendField L).orderAt_nat q).symm ▸ Ideal.add_mem _ hk_mem ht_mem)
          (Finset.sum_insert hk)).trans ?_
        have hadd : (G.extendField L).orderTerm (q : ℤ)
            (c k • G.scalarT L (xk k) + ∑ j ∈ t, c j • G.scalarT L (xk j))
            (((G.extendField L).orderAt_nat q).symm ▸ Ideal.add_mem _ hk_mem ht_mem) =
            (G.extendField L).orderTerm (q : ℤ) (c k • G.scalarT L (xk k))
              (((G.extendField L).orderAt_nat q).symm ▸ hk_mem) +
            (G.extendField L).orderTerm (q : ℤ) (∑ j ∈ t, c j • G.scalarT L (xk j))
              (((G.extendField L).orderAt_nat q).symm ▸ ht_mem) := by
          apply (G.extendField L).orderSumEquiv.injective
          rw [map_add, (G.extendField L).orderSumEquiv_nat q _ (Ideal.add_mem _ hk_mem ht_mem),
            (G.extendField L).orderSumEquiv_nat q _ hk_mem,
            (G.extendField L).orderSumEquiv_nat q _ ht_mem]
          exact (Symbol.term_add (G.extendField L).F hk_mem ht_mem).symm
        have hsmul : (G.extendField L).orderTerm (q : ℤ) (c k • G.scalarT L (xk k))
            (((G.extendField L).orderAt_nat q).symm ▸ hk_mem) =
            c k • G.scalarOrderSum L
              (G.orderTerm (q : ℤ) (xk k) ((G.orderAt_nat q).symm ▸ hxk_F k)) := by
          rw [G.scalarOrderSum_term L (q : ℤ) (xk k) ((G.orderAt_nat q).symm ▸ hxk_F k)]
          apply (G.extendField L).orderSumEquiv.injective
          rw [map_smul, (G.extendField L).orderSumEquiv_nat q _ hk_mem,
            (G.extendField L).orderSumEquiv_nat q _ (hxk_FL k)]
          exact (Symbol.term_smul (hxk_FL k) (c k) hk_mem).symm
        rw [hadd, hsmul, ih ht_mem, Finset.sum_insert hk]
    have hτ_zL : τT zL = ∑ k ∈ s, σ (Scalar.basis K L k) • G.scalarT L (xk k) := by
      conv_lhs => rw [← hs]
      rw [ringEquiv_map_sum]
      refine Finset.sum_congr rfl fun k _ => galoisAct_apply_smul _ σ _ _
    have hL_eq : (G.extendField L).orderTerm (q : ℤ) (τT zL)
          (((G.extendField L).orderAt_nat q).symm ▸ hF_σ) =
        ∑ k ∈ s, σ (Scalar.basis K L k) • G.scalarOrderSum L
          (G.orderTerm (q : ℤ) (xk k) ((G.orderAt_nat q).symm ▸ hxk_F k)) :=
      ((G.extendField L).orderTerm_congr
        (hx := ((G.extendField L).orderAt_nat q).symm ▸ hF_σ)
        (hy := ((G.extendField L).orderAt_nat q).symm ▸ (hτ_zL ▸ hF_σ))
        hτ_zL).trans (hterm_lin s (fun k => σ (Scalar.basis K L k)) (hτ_zL ▸ hF_σ))
    have hR_eq : (G.extendField L).orderTerm (q : ℤ) zL
          (((G.extendField L).orderAt_nat q).symm ▸ hF_inv) =
        ∑ k ∈ s, Scalar.basis K L k • G.scalarOrderSum L
          (G.orderTerm (q : ℤ) (xk k) ((G.orderAt_nat q).symm ▸ hxk_F k)) :=
      ((G.extendField L).orderTerm_congr
        (hx := ((G.extendField L).orderAt_nat q).symm ▸ hF_inv)
        (hy := ((G.extendField L).orderAt_nat q).symm ▸ (hs.symm ▸ hF_inv))
        hs.symm).trans (hterm_lin s (Scalar.basis K L) (hs.symm ▸ hF_inv))
    rw [hL_eq, hR_eq, ringEquiv_map_sum]
    refine Finset.sum_congr rfl fun k _ => (galoisAct_apply_smul (G.scalarOrderSum_extends L) σ _ _).symm
  have hsym_comm : (Direct.maps (red.extendField L)).symbol
        (τO ((G.extendField L).orderTerm (q : ℤ) zL
          (((G.extendField L).orderAt_nat q).symm ▸ hF_inv))) =
      τE ((Direct.maps (red.extendField L)).symbol
        ((G.extendField L).orderTerm (q : ℤ) zL
          (((G.extendField L).orderAt_nat q).symm ▸ hF_inv))) := by
    apply (G.scalarExt_extends L).part_separates
    intro u
    have h1 := (G.scalarOrderSum_extends L).part_natural (G.scalarExt_extends L)
      red.orderSumSymbol.toAlgHom (red.extendField L).orderSumSymbol.toAlgHom
      (red.orderSumSymbol_scalar L) u
      (τO ((G.extendField L).orderTerm (q : ℤ) zL
        (((G.extendField L).orderAt_nat q).symm ▸ hF_inv)))
    have h2 := (G.scalarOrderSum_extends L).part_natural (G.scalarExt_extends L)
      red.orderSumSymbol.toAlgHom (red.extendField L).orderSumSymbol.toAlgHom
      (red.orderSumSymbol_scalar L) (u.comp σ.toLinearMap)
      ((G.extendField L).orderTerm (q : ℤ) zL
        (((G.extendField L).orderAt_nat q).symm ▸ hF_inv))
    change (G.scalarExt_extends L).part u
        ((red.extendField L).orderSumSymbol.toAlgHom
          (τO ((G.extendField L).orderTerm (q : ℤ) zL _))) =
      (G.scalarExt_extends L).part u
        (τE ((red.extendField L).orderSumSymbol.toAlgHom
          ((G.extendField L).orderTerm (q : ℤ) zL _)))
    rw [h1, galoisAct_part, galoisAct_part, h2]
  rw [hterm_comm, hsym_comm]

/-- **Galois invariance of the Theorem A splitting**:
Over ANY field extension `L / K` of characteristic two, any splitting
`φL : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T` commutes with the natural action of
every `σ : L ≃ₐ[K] L`. -/
theorem galois_invariant {G : AffineGroup K A} (red : G.Reductive)
    {φL : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T}
    (hφL : IsSplitting (G.extendField L) (red.extendField L) φL)
    (σ : L ≃ₐ[K] L) (x : (G.extendField L).FirstExt) :
    galoisAct (G.scalarT_extends L) σ (φL x) = φL (galoisAct (G.scalarExt_extends L) σ x) := by
  let τE := galoisAct (G.scalarExt_extends L) σ
  let τE_inv := galoisAct (G.scalarExt_extends L) σ.symm
  let τT := galoisAct (G.scalarT_extends L) σ
  let τT_inv := galoisAct (G.scalarT_extends L) σ.symm
  have hτE_lr : ∀ y : (G.extendField L).FirstExt, τE (τE_inv y) = y := fun y => by
    have h := DFunLike.congr_fun (galoisAct_symm (G.scalarExt_extends L) σ) y
    exact (congrArg τE h.symm).trans (τE.apply_symm_apply y)
  have hτE_rl : ∀ y : (G.extendField L).FirstExt, τE_inv (τE y) = y := fun y => by
    have h := DFunLike.congr_fun (galoisAct_symm (G.scalarExt_extends L) σ) (τE y)
    exact h.symm.trans (τE.symm_apply_apply y)
  have hτT_lr : ∀ z : (G.extendField L).T, τT (τT_inv z) = z := fun z => by
    have h := DFunLike.congr_fun (galoisAct_symm (G.scalarT_extends L) σ) z
    exact (congrArg τT h.symm).trans (τT.apply_symm_apply z)
  have hτT_rl : ∀ z : (G.extendField L).T, τT_inv (τT z) = z := fun z => by
    have h := DFunLike.congr_fun (galoisAct_symm (G.scalarT_extends L) σ) (τT z)
    exact h.symm.trans (τT.symm_apply_apply z)
  -- Conjugate `φL` by `σ` to obtain another `L`-algebra equivalence `φσ`.
  let φσ : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T :=
    { toFun := fun y => τT (φL (τE_inv y))
      invFun := fun z => τE (φL.symm (τT_inv z))
      left_inv := fun y => by dsimp only; rw [hτT_rl, AlgEquiv.symm_apply_apply, hτE_lr]
      right_inv := fun z => by dsimp only; rw [hτE_rl, AlgEquiv.apply_symm_apply, hτT_lr]
      map_mul' := fun y₁ y₂ => by rw [map_mul, map_mul, map_mul]
      map_add' := fun y₁ y₂ => by rw [map_add, map_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, galoisAct_smul, map_one,
          map_smul, map_one, galoisAct_smul, map_one, AlgEquiv.apply_symm_apply,
          ← Algebra.algebraMap_eq_smul_one] }
  -- Helper: `τE` and `τT` intertwine the group actions with `twistDual`.
  have hτE_act : ∀ (v : (G.extendField L).Dual) (y : (G.extendField L).FirstExt),
      τE ((G.extendField L).extAction.rep.action v y) =
        (G.extendField L).extAction.rep.action (twistDual G σ v) (τE y) := fun v y =>
    galois_linear_comm (G.scalarExt_extends L) σ
      ((G.extendField L).extAction.rep.action v)
      ((G.extendField L).extAction.rep.action (twistDual G σ v))
      (fun m => by
        apply (G.scalarExt_extends L).part_separates
        intro u
        rw [galoisAct_part, G.scalarExt_action, G.scalarExt_action, lowerDual_twistDual]) y
  have hτT_act : ∀ (v : (G.extendField L).Dual) (z : (G.extendField L).T),
      τT ((G.extendField L).tateAction.rep.action v z) =
        (G.extendField L).tateAction.rep.action (twistDual G σ v) (τT z) := fun v z =>
    galois_linear_comm (G.scalarT_extends L) σ
      ((G.extendField L).tateAction.rep.action v)
      ((G.extendField L).tateAction.rep.action (twistDual G σ v))
      (fun m => by
        apply (G.scalarT_extends L).part_separates
        intro u
        rw [galoisAct_part, G.scalarT_action, G.scalarT_action, lowerDual_twistDual]) z
  have htwist_cancel : ∀ v : (G.extendField L).Dual, twistDual G σ (twistDual G σ.symm v) = v := by
    intro v; apply Dual.ext; intro a
    change σ (σ.symm (v.lin (galoisAct (Scalar.Extends.original K L A) σ.symm.symm
      (galoisAct (Scalar.Extends.original K L A) σ.symm a)))) = v.lin a
    rw [← galoisAct_symm, RingEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
  -- Prove `IsSplitting` for `φσ`!
  have hφσ : IsSplitting (G.extendField L) (red.extendField L) φσ := by
    refine ⟨?_, ?_⟩
    · apply rationalIso_of_equivariant
      apply AlgebraAction.equivariant_action.mpr
      intro v y
      change (G.extendField L).tateAction.rep.action v (τT (φL (τE_inv y))) =
        τT (φL (τE_inv ((G.extendField L).extAction.rep.action v y)))
      have h1 : (G.extendField L).tateAction.rep.action v (τT (φL (τE_inv y))) =
          τT ((G.extendField L).tateAction.rep.action (twistDual G σ.symm v) (φL (τE_inv y))) := by
        rw [hτT_act, htwist_cancel]
      have h2 : (G.extendField L).tateAction.rep.action (twistDual G σ.symm v) (φL (τE_inv y)) =
          φL ((G.extendField L).extAction.rep.action (twistDual G σ.symm v) (τE_inv y)) :=
        AlgebraAction.Equivariant.on_rep hφL.equivariant.forward (twistDual G σ.symm v) (τE_inv y)
      rw [h1, h2]
      congr 2
      apply τE.injective
      have ha := hτE_act (twistDual G σ.symm v) (τE_inv y)
      have hb : (G.extendField L).extAction.rep.action (twistDual G σ (twistDual G σ.symm v))
            (τE (τE_inv y)) =
          (G.extendField L).extAction.rep.action v y :=
        congrArg₂ (fun d u => (G.extendField L).extAction.rep.action d u) (htwist_cancel v) (hτE_lr y)
      exact ha.trans (hb.trans (hτE_lr ((G.extendField L).extAction.rep.action v y)).symm)
    · intro q y hy
      have hy_deg : τE_inv y ∈ (G.extendField L).FirstExtq q :=
        galoisAct_mem_FirstExtq (G := G) σ.symm q y hy
      obtain ⟨hF_inv, hsym_inv⟩ := hφL.lifts q (τE_inv y) hy_deg
      obtain ⟨hF_σ, hsym_σ⟩ := galoisAct_symbol_comm (G := G) red σ q (φL (τE_inv y)) hF_inv
      refine ⟨hF_σ, ?_⟩
      exact (hsym_σ.trans (congrArg τE hsym_inv)).trans (hτE_lr y)
  -- By unconditional uniqueness `IsSplitting.unique`, `φσ = φL`!
  have huniq := IsSplitting.unique (red.extendField L) hφσ hφL
  have hx' := congrArg (fun e : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T => e (τE x)) huniq
  have hL : φσ (τE x) = τT (φL x) := by
    change τT (φL (τE_inv (τE x))) = τT (φL x)
    rw [hτE_rl]
  exact hL.symm.trans hx'

/-- **Galois descent of the Theorem A splitting**:
For ANY Galois extension `[IsGalois K L]` (finite or infinite!), if `(G.extendField L)` admits a
splitting `φL`, then `φL` descends uniquely to `K`. -/
theorem galois_descend [IsGalois K L] {G : AffineGroup K A} (red : G.Reductive)
    {φL : (G.extendField L).FirstExt ≃ₐ[L] (G.extendField L).T}
    (hφL : IsSplitting (G.extendField L) (red.extendField L) φL) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  classical
  have himg : ∀ x : G.FirstExt, ∃ y : G.T, G.scalarT L y = φL (G.scalarExt L x) := by
    intro x
    set z := φL (G.scalarExt L x)
    have hz_inv : ∀ σ : L ≃ₐ[K] L, galoisAct (G.scalarT_extends L) σ z = z := fun σ => by
      dsimp only [z]
      rw [galois_invariant red hφL σ (G.scalarExt L x),
        galoisAct_apply_i (G.scalarExt_extends L) σ x]
    let bT := Module.Basis.ofVectorSpace K G.T
    let eR := TensorProduct.equivFinsuppOfBasisRight (M := L) bT
    let w := eR ((G.scalarT_extends L).equiv.symm z)
    have hw_fix : ∀ (i : _) (σ : L ≃ₐ[K] L), σ (w i) = w i := by
      intro i σ
      have h1 : (G.scalarT_extends L).equiv.symm (galoisAct (G.scalarT_extends L) σ z) =
          Algebra.TensorProduct.congr σ (AlgEquiv.refl : G.T ≃ₐ[K] G.T)
            ((G.scalarT_extends L).equiv.symm z) := by
        unfold galoisAct
        simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
      have h2 := congrArg (fun t => eR ((G.scalarT_extends L).equiv.symm t) i) (hz_inv σ)
      rw [h1] at h2
      have hcomm : ∀ t : L ⊗[K] G.T,
          eR (Algebra.TensorProduct.congr σ (AlgEquiv.refl : G.T ≃ₐ[K] G.T) t) i =
            σ (eR t i) := by
        intro t
        induction t using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
        | tmul c m =>
          change eR (σ c ⊗ₜ[K] m) i = σ (eR (c ⊗ₜ[K] m) i)
          rw [TensorProduct.equivFinsuppOfBasisRight_apply,
            TensorProduct.equivFinsuppOfBasisRight_apply]
          change bT.repr m i • σ c = σ (bT.repr m i • c)
          rw [map_smul]
      rwa [hcomm] at h2
    have hw_in_K : ∀ i, ∃ k : K, algebraMap K L k = w i := fun i => by
      have hmem : w i ∈ IntermediateField.fixedField (⊥ : IntermediateField K L).fixingSubgroup := by
        intro ⟨σ, _⟩; exact hw_fix i σ
      rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
      exact IntermediateField.mem_bot.mp hmem
    choose c hc using hw_in_K
    refine ⟨∑ j ∈ w.support, c j • bT j, ?_⟩
    rw [← (G.scalarT_extends L).equiv_one]
    apply (G.scalarT_extends L).equiv.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    have hcalc : (1 : L) ⊗ₜ[K] (∑ j ∈ w.support, c j • bT j) =
        ∑ j ∈ w.support, w j ⊗ₜ[K] bT j := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one, hc j]
    have heR_inv : eR.symm w = ∑ j ∈ w.support, w j ⊗ₜ[K] bT j :=
      TensorProduct.equivFinsuppOfBasisRight_symm_apply bT w
    rw [hcalc, ← heR_inv, LinearEquiv.symm_apply_apply]
  obtain ⟨φ, hφ, _⟩ := hφL.descend L himg
  exact ⟨φ, hφ, fun ψ hψ => IsSplitting.unique red hψ hφ⟩

/-- **Unconditional existence & uniqueness of the Theorem A splitting over EVERY perfect field `K`
of characteristic two (`cor:field` — perfect fields, including `𝔽₂`, `𝔽_{2^n}`, etc.)**. -/
theorem existsUnique_splitting_perfect [PerfectField K] {G : AffineGroup K A} (red : G.Reductive) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  have : Algebra.IsSeparable K (AlgebraicClosure K) :=
    ⟨fun x => PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))⟩
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  exact galois_descend red (canonicalSplittingAlgClosed_spec (red.extendField (AlgebraicClosure K)))

/-- The canonical Theorem A splitting over any perfect characteristic-two field `K`. -/
def canonicalSplittingPerfect [PerfectField K] {G : AffineGroup K A} (red : G.Reductive) :
    G.FirstExt ≃ₐ[K] G.T :=
  (existsUnique_splitting_perfect red).choose

theorem canonicalSplittingPerfect_spec [PerfectField K] {G : AffineGroup K A} (red : G.Reductive) :
    IsSplitting G red (canonicalSplittingPerfect red) :=
  (existsUnique_splitting_perfect red).choose_spec.1

/-- **Unconditional constant extended Rees theorem (`eq:constant`) over EVERY perfect field `K`
of characteristic two**. -/
def constantReesEquiv_perfect [PerfectField K] {G : AffineGroup K A} (red : G.Reductive) :
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  (canonicalSplittingPerfect_spec red).constantReesEquiv

/-- **Arbitrary (possibly imperfect) characteristic-two fields (`cor:field`) — groups descending
from a perfect subfield (e.g. split Chevalley groups over `𝔽₂`):**
If `G` is the scalar extension to `K` of a reductive group `G₀` over a perfect char-2 subfield
`k₀` (such as `𝔽₂`), then `G` admits a unique multiplicative splitting over `K`. -/
theorem existsUnique_splitting_of_perfect_model {k₀ A₀ : Type} [Field k₀] [CharP k₀ 2]
    [PerfectField k₀] [Algebra k₀ K]
    [CommRing A₀] [Algebra k₀ A₀] [Algebra.FiniteType k₀ A₀]
    (G₀ : AffineGroup k₀ A₀) (red₀ : G₀.Reductive) :
    ∃! φ : (G₀.extendField K).FirstExt ≃ₐ[K] (G₀.extendField K).T,
      IsSplitting (G₀.extendField K) (red₀.extendField K) φ := by
  obtain ⟨φ₀, hφ₀, _⟩ := existsUnique_splitting_perfect red₀
  exact ⟨extendSplitting K φ₀, hφ₀.baseChange K,
    fun ψ hψ => IsSplitting.unique (red₀.extendField K) hψ (hφ₀.baseChange K)⟩

/-- **Arbitrary (possibly imperfect) characteristic-two fields (`cor:field`) — Galois-split models
(Milne [23.28, 23.55–23.56]):**
If `G` over ANY field `K` of characteristic two becomes isomorphic after a Galois extension
`L / K` to the base change of a reductive group `G₀` over a perfect subfield `k₀` (e.g. `𝔽₂`),
then `G` admits a unique multiplicative splitting `φ : G.FirstExt ≃ₐ[K] G.T` over `K` (and hence
satisfies `eq:constant` over `K`). -/
theorem existsUnique_splitting_of_separable_perfect_model [IsGalois K L]
    {G : AffineGroup K A} (red : G.Reductive)
    {k₀ A₀ : Type} [Field k₀] [CharP k₀ 2] [PerfectField k₀] [Algebra k₀ L]
    [CommRing A₀] [Algebra k₀ A₀] [Algebra.FiniteType k₀ A₀]
    (G₀ : AffineGroup k₀ A₀) (red₀ : G₀.Reductive)
    (f : (G.extendField L).Hom (G₀.extendField L))
    (g : (G₀.extendField L).Hom (G.extendField L))
    (hfg : ∀ b, g.pull (f.pull b) = b) (hgf : ∀ a, f.pull (g.pull a) = a) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  obtain ⟨φ₀, hφ₀, _⟩ := existsUnique_splitting_of_perfect_model (K := L) G₀ red₀
  exact galois_descend red (transportSplitting_isSplitting (red₀.extendField L) (red.extendField L)
    g f hgf hfg hφ₀)

/-- **Split-basepoint descent over ANY (possibly imperfect) characteristic-two field `K`
(`baseline/cohomology.tex` L1782–1785):**
Whenever `G` has `K`-rational evaluations `e_y : G.T →ₐ[K] A` and `e_X : G.FirstExt →ₐ[K] A`
(e.g. from a `K`-split pinning) whose scalar extensions to `L = AlgebraicClosure K` intertwine
`canonicalSplittingAlgClosed (red.extendField L)`, the splitting descends uniquely to `K`. -/
theorem existsUnique_splitting_of_split_basepoints {G : AffineGroup K A} (red : G.Reductive)
    (eT : G.T →ₐ[K] A) (eE : G.FirstExt →ₐ[K] A)
    (hcompat : ∀ (x : G.FirstExt),
      let Lbar := AlgebraicClosure K
      let φbar := canonicalSplittingAlgClosed (red.extendField Lbar)
      (Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT)
        ((G.scalarT_extends Lbar).equiv.symm (φbar (G.scalarExt Lbar x))) =
      (1 : Lbar) ⊗ₜ[K] (eE x))
    (heT_inj : Function.Injective eT) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ := by
  classical
  let Lbar := AlgebraicClosure K
  let φbar := canonicalSplittingAlgClosed (red.extendField Lbar)
  have hφbar := canonicalSplittingAlgClosed_spec (red.extendField Lbar)
  have himg : ∀ x : G.FirstExt, ∃ y : G.T, G.scalarT Lbar y = φbar (G.scalarExt Lbar x) := by
    intro x
    let iT := G.scalarT_extends Lbar
    obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : Lbar) ≠ 0)
    let y : G.T := iT.part u (φbar (G.scalarExt Lbar x))
    have hmap_inj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT) := by
      intro a b hab
      obtain ⟨sa, hsa⟩ := Scalar.tensor_sum K Lbar a
      obtain ⟨sb, hsb⟩ := Scalar.tensor_sum K Lbar b
      let s := sa ∪ sb
      have ha' : ∑ j ∈ s, Scalar.basis K Lbar j ⊗ₜ[K] slice ((Scalar.basis K Lbar).coord j) a = a := by
        dsimp only [s]
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact hsa
        · intro j _ hj
          have h0 : slice ((Scalar.basis K Lbar).coord j) a = 0 := by
            conv_lhs => rw [← hsa]
            rw [map_sum]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [slice_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (fun h => hj (by subst h; exact hk)), zero_smul]
          rw [h0, TensorProduct.tmul_zero]
      have hb' : ∑ j ∈ s, Scalar.basis K Lbar j ⊗ₜ[K] slice ((Scalar.basis K Lbar).coord j) b = b := by
        dsimp only [s]
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact hsb
        · intro j _ hj
          have h0 : slice ((Scalar.basis K Lbar).coord j) b = 0 := by
            conv_lhs => rw [← hsb]
            rw [map_sum]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [slice_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (fun h => hj (by subst h; exact hk)), zero_smul]
          rw [h0, TensorProduct.tmul_zero]
      rw [← ha', ← hb']
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      apply heT_inj
      have hslice := congrArg (slice ((Scalar.basis K Lbar).coord j)) hab
      have hcomm : ∀ z : Lbar ⊗[K] G.T,
          slice ((Scalar.basis K Lbar).coord j)
            (Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT z) =
          eT (slice ((Scalar.basis K Lbar).coord j) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add p q hp hq => simp only [map_add, hp, hq]
        | tmul c t =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, slice_tmul, slice_tmul, map_smul]
      rwa [hcomm a, hcomm b] at hslice
    have heTy : eT y = eE x := by
      have hslice := congrArg (slice u) (hcompat x)
      rw [slice_tmul, hu, one_smul] at hslice
      have hcomm : ∀ z : Lbar ⊗[K] G.T,
          slice u (Algebra.TensorProduct.map (AlgHom.id Lbar Lbar) eT z) = eT (slice u z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add p q hp hq => simp only [map_add, hp, hq]
        | tmul c t =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, slice_tmul, slice_tmul, map_smul]
      rw [hcomm] at hslice
      exact hslice
    refine ⟨y, ?_⟩
    rw [← iT.equiv_one y]
    apply iT.equiv.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply hmap_inj
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, heTy, hcompat x]
  obtain ⟨φ, hφ, _⟩ := hφbar.descend Lbar himg
  exact ⟨φ, hφ, fun ψ hψ => IsSplitting.unique red hψ hφ⟩

end GaloisDescent

end
end CharTwo.Extension.Splitting

#print axioms CharTwo.Extension.Splitting.stabilizer_yStar_eq_stabilizer_X
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_algClosed
#print axioms CharTwo.Extension.Splitting.constantReesEquiv_algClosed
#print axioms CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_orbit_formula
#print axioms CharTwo.Extension.Splitting.splitting_commutes_iso
#print axioms CharTwo.Extension.Splitting.pullT_mem_F_iff_of_centralIsogeny
#print axioms CharTwo.Extension.Splitting.splitting_commutes_centralIsogeny
#print axioms CharTwo.Extension.Splitting.splitting_commutes_centralIsogeny_general
#print axioms CharTwo.Extension.Splitting.splitting_commutes_levi
#print axioms CharTwo.Extension.Splitting.galois_invariant
#print axioms CharTwo.Extension.Splitting.galois_descend
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_perfect
#print axioms CharTwo.Extension.Splitting.constantReesEquiv_perfect
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_perfect_model
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_separable_perfect_model
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_split_basepoints
