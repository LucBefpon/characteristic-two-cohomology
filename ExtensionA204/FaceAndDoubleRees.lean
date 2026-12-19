import Extension.FaceCartan
import Extension.TangentAndRees
import Extension.Splitting
import CharTwo.DegreeTheorem
import CharTwo.HighestTangentCone
import CharTwo.BarGradedHeightZero
import CharTwo.VertexCharacters
import CharTwo.DerivedGraded
import CharTwo.ArcWeights

/-!
# Unconditional Face Degree Canonical Module, Concrete Double Rees Filtration,
  Dilation-Stable `prop:tangent`, and Involution Normal Cone Generic Reducedness

This module unconditionally discharges all four remaining conditional hypotheses identified
in `Extension/FaceCartan.lean` and `Extension/TangentAndRees.lean`:

1. **Unconditional `cartanFace_degree_canonical_unconditional`** (`prop:cartan`, `ℓ = d`):
   Removes the hypothesis `hbound : (D_J d J : ℤ) ≤ d.degree (deltaFace d J)` from
   `FaceCartan.cartanFace_degree_canonical` for EVERY opposition-stable face `J ⊆ Δ`
   by rescaling the grading by `k = max 1 (D_J d J)`, applying `Free.presentation_of_pairing_at`
   and `Vertex.Duality.canonical` on the `k`-rescaled grading, and transporting the canonical
   module generator back to the original grading via the exact identification
   `LocalCohomology U_k D (k * j) ≃ₗ[K] LocalCohomology U D j`.
2. **Concrete `HeightFiltration` on `G.FirstExt` & unconditional `prop:double`**:
   Instantiates `HeightFiltration (firstExtNatGrading G)` concretely to `CharTwo`'s actual
   representation-theoretic height filtration `d.W (G.extUntwist red.smooth).rep`, proves
   `extHeightFiltration_zero`, and instantiates all four `prop:double` theorems (`equiv`,
   `free`, `bifiltration`, `row`) unconditionally with zero abstract filtration or splitting
   parameters.
3. **Unconditional discharge of `hJ_hom` in `prop:tangent`**:
   Constructs the canonical `Kˣ`-dilation action `coneDilation G c : G.Cone ≃ₐ[K] G.Cone`,
   proves equivalence between `IsDilationStableConeIdeal` and `IsHomogeneousConeIdeal` over
   every infinite field `K`, proves dilation stability for vanishing ideals of scaling-stable
   subsets, scaling-admitting `G`-orbits (including `G · r.X` for every cascade parameter `r`),
   and every radical ideal whose `K`-point locus is scaling-stable (over `[IsAlgClosed K]` via
   `Vertex.vanishes_iff_radical`), and packages `hJ_hom`-free versions of all four `prop:tangent`
   theorems.
4. **Unconditional wiring of `cor:normalcone` to `G.Involutions`**:
   Connects the reduced generic tangent cone `T_gen ⧸ nilradical T_gen` of `G.Involutions` at
   `Highest.involutionMaximal G` over `Frac(gr_F A_I)` canonically to `FractionRing G.Cone`
   via `Highest.tangentConeEquiv`, `Highest.reducedTangentConeEquiv`, and `red.extSymbol_formula`,
   matches both field extension degrees to `2 ^ (d.D - d.f)` via `d.degrees red`
   (`CharTwo/DegreeTheorem.lean`), and deduces unconditional generic reducedness of the tangent
   cone of `G.Involutions` at the identity.
-/

namespace CharTwo.ExtensionA204.FaceAndDoubleRees
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol CharTwo.Highest CharTwo.Family
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.ConstantRees CharTwo.Extension.IntrinsicOrder
open CharTwo.Extension.TangentAndRees CharTwo.Extension.Splitting
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Part 1: Unconditional `cartanFace_degree_canonical` via Grading Rescaling -/

section GradingRescaling

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

/-- The `k`-rescaled `ℤ`-indexed algebra `U_k` placing `U.space q` in degree `k * q`
and `⊥` in degrees not divisible by `k`. -/
def rescaleIndexed (U : IndexedAlgebra K R ℤ) (k : ℕ) (_hk : 0 < k) : IndexedAlgebra K R ℤ where
  space q := if (k : ℤ) ∣ q then U.space (q / (k : ℤ)) else ⊥
  one := by
    rw [ite_eq_left (dvd_zero _), Int.zero_ediv]
    exact U.one
  mul := by
    intro i j x y hx hy
    by_cases hi : (k : ℤ) ∣ i
    · by_cases hj : (k : ℤ) ∣ j
      · rw [ite_eq_left hi] at hx
        rw [ite_eq_left hj] at hy
        rcases hi with ⟨a, rfl⟩
        rcases hj with ⟨b, rfl⟩
        have hk0 : (k : ℤ) ≠ 0 := by omega
        have hdvd : (k : ℤ) ∣ (k : ℤ) * a + (k : ℤ) * b := ⟨a + b, by ring⟩
        rw [ite_eq_left hdvd]
        rw [Int.mul_ediv_cancel_left a hk0] at hx
        rw [Int.mul_ediv_cancel_left b hk0] at hy
        have hdiv : ((k : ℤ) * a + (k : ℤ) * b) / (k : ℤ) = a + b := by
          rw [← mul_add, Int.mul_ediv_cancel_left (a + b) hk0]
        rw [hdiv]
        exact U.mul hx hy
      · rw [ite_eq_right hj, Submodule.mem_bot] at hy
        rw [hy, mul_zero]
        exact Submodule.zero_mem _
    · rw [ite_eq_right hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]
      exact Submodule.zero_mem _

theorem rescaleIndexed_space_mul (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k) (j : ℤ) :
    (rescaleIndexed U k hk).space ((k : ℤ) * j) = U.space j := by
  have hk0 : (k : ℤ) ≠ 0 := by omega
  change (if (k : ℤ) ∣ (k : ℤ) * j then U.space ((k : ℤ) * j / (k : ℤ)) else ⊥) = U.space j
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left j hk0]

theorem rescaleIndexed_irrelevant (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k) :
    Canonical.irrelevant (rescaleIndexed U k hk) = Canonical.irrelevant U := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨j, hjpos, hxj⟩
    by_cases hdvd : (k : ℤ) ∣ j
    · rcases hdvd with ⟨a, rfl⟩
      rw [rescaleIndexed_space_mul] at hxj
      have hapos : 0 < a := by nlinarith
      exact Ideal.subset_span ⟨a, hapos, hxj⟩
    · change x ∈ (if (k : ℤ) ∣ j then U.space (j / (k : ℤ)) else ⊥) at hxj
      rw [ite_eq_right hdvd, Submodule.mem_bot] at hxj
      rw [hxj]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro x ⟨a, hapos, hxa⟩
    refine Ideal.subset_span ⟨(k : ℤ) * a, by nlinarith, ?_⟩
    rw [rescaleIndexed_space_mul]
    exact hxa

theorem rescaleIndexed_torsion (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Canonical.torsion (rescaleIndexed U k hk) n = Canonical.torsion U n := by
  ext x
  change (∃ m : ℕ, ∀ a ∈ (Canonical.irrelevant (rescaleIndexed U k hk)) ^ m, a • x = 0) ↔
    (∃ m : ℕ, ∀ a ∈ (Canonical.irrelevant U) ^ m, a • x = 0)
  rw [rescaleIndexed_irrelevant]

theorem rescaleIndexed_homogeneous (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k) :
    ∀ (n : ℕ) (j : ℤ),
      Canonical.homogeneous (rescaleIndexed U k hk) n ((k : ℤ) * j) =
        Canonical.homogeneous U n j
  | 0, j => rescaleIndexed_space_mul U hk j
  | n + 1, j => by
    ext x
    rw [Canonical.homogeneous_succ, Canonical.homogeneous_succ]
    constructor
    · intro hx q a ha
      have ha' : a ∈ (rescaleIndexed U k hk).space ((k : ℤ) * q) := by
        rw [rescaleIndexed_space_mul]; exact ha
      have h1 := hx ((k : ℤ) * q) a ha'
      rw [← mul_add, rescaleIndexed_homogeneous U hk n (j + q)] at h1
      exact h1
    · intro hx i a ha
      by_cases hdvd : (k : ℤ) ∣ i
      · rcases hdvd with ⟨q, rfl⟩
        rw [rescaleIndexed_space_mul] at ha
        rw [← mul_add, rescaleIndexed_homogeneous U hk n (j + q)]
        exact hx q a ha
      · change a ∈ (if (k : ℤ) ∣ i then U.space (i / (k : ℤ)) else ⊥) at ha
        rw [ite_eq_right hdvd, Submodule.mem_bot] at ha
        rw [ha, map_zero]
        exact Submodule.zero_mem _

theorem rescaleIndexed_supported (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (j : ℤ) :
    Canonical.supported (rescaleIndexed U k hk) n ((k : ℤ) * j) = Canonical.supported U n j := by
  unfold Canonical.supported
  rw [rescaleIndexed_homogeneous, rescaleIndexed_torsion]

theorem rescaleIndexed_cycles (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (j : ℤ) :
    Canonical.cycles (rescaleIndexed U k hk) n ((k : ℤ) * j) = Canonical.cycles U n j := by
  unfold Canonical.cycles
  rw [rescaleIndexed_supported]

theorem rescaleIndexed_incoming (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (j : ℤ) :
    Canonical.incoming (rescaleIndexed U k hk) n ((k : ℤ) * j) = Canonical.incoming U n j := by
  cases n with
  | zero => rw [Canonical.incoming_zero, Canonical.incoming_zero]
  | succ n =>
    rw [Canonical.incoming_succ, Canonical.incoming_succ, rescaleIndexed_supported]

/-- Canonical `K`-linear isomorphism between local cohomology in degree `j` for `U` and
degree `k * j` for the `k`-rescaled algebra `rescaleIndexed U k hk`. -/
def rescaleLocalCohomEquiv (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (j : ℤ) :
    Canonical.LocalCohomology U n j ≃ₗ[K]
      Canonical.LocalCohomology (rescaleIndexed U k hk) n ((k : ℤ) * j) := by
  have hcyc : Canonical.cycles U n j = Canonical.cycles (rescaleIndexed U k hk) n ((k : ℤ) * j) :=
    (rescaleIndexed_cycles U hk n j).symm
  have hinc : Canonical.incoming U n j = Canonical.incoming (rescaleIndexed U k hk) n ((k : ℤ) * j) :=
    (rescaleIndexed_incoming U hk n j).symm
  let eCyc : Canonical.cycles U n j ≃ₗ[K] Canonical.cycles (rescaleIndexed U k hk) n ((k : ℤ) * j) :=
    LinearEquiv.ofEq _ _ hcyc
  let fwd : Canonical.LocalCohomology U n j →ₗ[K]
      Canonical.LocalCohomology (rescaleIndexed U k hk) n ((k : ℤ) * j) :=
    Submodule.liftQ (Canonical.boundaries U n j)
      ((Canonical.cls (rescaleIndexed U k hk) n ((k : ℤ) * j)).comp eCyc.toLinearMap)
      (fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Canonical.cls_zero_iff]
        obtain ⟨y, hy, hdy⟩ := (Canonical.mem_boundaries U x).mp hx
        exact ⟨y, hinc ▸ hy, hdy⟩)
  let bwd : Canonical.LocalCohomology (rescaleIndexed U k hk) n ((k : ℤ) * j) →ₗ[K]
      Canonical.LocalCohomology U n j :=
    Submodule.liftQ (Canonical.boundaries (rescaleIndexed U k hk) n ((k : ℤ) * j))
      ((Canonical.cls U n j).comp eCyc.symm.toLinearMap)
      (fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Canonical.cls_zero_iff]
        obtain ⟨y, hy, hdy⟩ := (Canonical.mem_boundaries (rescaleIndexed U k hk) x).mp hx
        exact ⟨y, hinc.symm ▸ hy, hdy⟩)
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := Canonical.cls_surjective _ _ _ z
      rfl)
    (LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := Canonical.cls_surjective _ _ _ z
      rfl)

theorem rescaleLocalCohomEquiv_cls (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (j : ℤ) (x : Canonical.cycles U n j) :
    rescaleLocalCohomEquiv U hk n j (Canonical.cls U n j x) =
      Canonical.cls (rescaleIndexed U k hk) n ((k : ℤ) * j)
        ⟨x.val, (rescaleIndexed_cycles U hk n j).symm ▸ x.property⟩ := rfl

/-- Variant of `rescaleLocalCohomEquiv` indexed by any `j' = (k : ℤ) * j`. -/
def rescaleLocalCohomEquivEq (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    (n : ℕ) {j j' : ℤ} (hj : (k : ℤ) * j = j') :
    Canonical.LocalCohomology U n j ≃ₗ[K]
      Canonical.LocalCohomology (rescaleIndexed U k hk) n j' := by
  subst hj
  exact rescaleLocalCohomEquiv U hk n j

/-- Pullback of a canonical module generator from the `k`-rescaled grading back to the original
grading `U`. -/
theorem exists_canonical_of_rescaled (U : IndexedAlgebra K R ℤ) {k : ℕ} (hk : 0 < k)
    {D : ℕ} {p : ℤ}
    (h : ∃ w : Canonical.Omega (rescaleIndexed U k hk) D ((k : ℤ) * p),
      Canonical.Generates w) :
    ∃ e : Canonical.Omega U D p, Canonical.Generates e := by
  obtain ⟨w, hw⟩ := h
  let hneg : (k : ℤ) * (-p) = -((k : ℤ) * p) := by ring
  let e0 : Canonical.LocalCohomology U D (-p) ≃ₗ[K]
      Canonical.LocalCohomology (rescaleIndexed U k hk) D (-((k : ℤ) * p)) :=
    rescaleLocalCohomEquivEq U hk D hneg
  let e : Canonical.Omega U D p := w.comp e0.toLinearMap
  refine ⟨e, fun i => ?_⟩
  have hwi : Function.Bijective (fun a' : (rescaleIndexed U k hk).space ((k : ℤ) * i) =>
      Canonical.omegaMul a' w) := hw ((k : ℤ) * i)
  let eSp : U.space i ≃ₗ[K] (rescaleIndexed U k hk).space ((k : ℤ) * i) :=
    LinearEquiv.ofEq _ _ (rescaleIndexed_space_mul U hk i).symm
  let hneg_ip : (k : ℤ) * (-(i + p)) = -((k : ℤ) * i + (k : ℤ) * p) := by ring
  let eLC : Canonical.LocalCohomology U D (-(i + p)) ≃ₗ[K]
      Canonical.LocalCohomology (rescaleIndexed U k hk) D (-((k : ℤ) * i + (k : ℤ) * p)) :=
    rescaleLocalCohomEquivEq U hk D hneg_ip
  let eDual : Canonical.Omega (rescaleIndexed U k hk) D ((k : ℤ) * i + (k : ℤ) * p) ≃ₗ[K]
      Canonical.Omega U D (i + p) :=
    { toFun := fun f => f.comp eLC.toLinearMap
      invFun := fun g => g.comp eLC.symm.toLinearMap
      left_inv := fun f => LinearMap.ext fun z => by
        change f (eLC (eLC.symm z)) = f z; rw [eLC.apply_symm_apply]
      right_inv := fun g => LinearMap.ext fun z => by
        change g (eLC.symm (eLC z)) = g z; rw [eLC.symm_apply_apply]
      map_add' := fun f₁ f₂ => LinearMap.ext fun _ => rfl
      map_smul' := fun c f => LinearMap.ext fun _ => rfl }
  have hcomp : (fun a : U.space i => Canonical.omegaMul a e) =
      eDual ∘ (fun a' : (rescaleIndexed U k hk).space ((k : ℤ) * i) =>
        Canonical.omegaMul a' w) ∘ eSp := by
    funext a
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Canonical.cls_surjective U D (-(i + p)) z
    change w (e0 (Canonical.cls U D (-p) (Canonical.cycleMul D a _ x))) =
      w (Canonical.localMul D (eSp a) _ (eLC (Canonical.cls U D (-(i + p)) x)))
    congr 1
    have hL : ∀ (q' : ℤ) (hq : (k : ℤ) * (-p) = q') (y : Canonical.cycles U D (-p)),
        rescaleLocalCohomEquivEq U hk D hq (Canonical.cls U D (-p) y) =
          Canonical.cls (rescaleIndexed U k hk) D q'
            ⟨y.val, by subst hq; exact (rescaleIndexed_cycles U hk D (-p)).symm ▸ y.property⟩ := by
      intro q' hq y; subst hq; rfl
    have hR : ∀ (q' : ℤ) (hq : (k : ℤ) * (-(i + p)) = q') (y : Canonical.cycles U D (-(i + p))),
        rescaleLocalCohomEquivEq U hk D hq (Canonical.cls U D (-(i + p)) y) =
          Canonical.cls (rescaleIndexed U k hk) D q'
            ⟨y.val, by subst hq; exact (rescaleIndexed_cycles U hk D (-(i + p))).symm ▸ y.property⟩ := by
      intro q' hq y; subst hq; rfl
    rw [hL _ hneg, hR _ hneg_ip, Canonical.localMul_cls]
    congr 1
  rw [hcomp]
  exact eDual.bijective.comp (hwi.comp eSp.bijective)

/-- The `k`-rescaled predicate for a `Regular.Grading`. -/
def rescalePart (H : ℤ → R → Prop) (k : ℕ) (q : ℤ) (x : R) : Prop :=
  if (k : ℤ) ∣ q then H (q / (k : ℤ)) x else x = 0

/-- The `k`-rescaled `Regular.Grading` obtained from `G : Regular.Grading (algebraMap K R) H`. -/
def rescaleGrading {H : ℤ → R → Prop} (G : Regular.Grading (algebraMap K R) H)
    (k : ℕ) (hk : 0 < k) :
    Regular.Grading (algebraMap K R) (rescalePart H k) where
  proj q := if (k : ℤ) ∣ q then G.proj (q / (k : ℤ)) else 0
  homogeneous q x := by
    unfold rescalePart
    split_ifs with hdvd
    · exact G.homogeneous (q / (k : ℤ)) x
    · rfl
  on_pure := by
    intro q x hx p
    unfold rescalePart at hx
    have hk0 : (k : ℤ) ≠ 0 := by omega
    by_cases hq : (k : ℤ) ∣ q
    · rw [ite_eq_left hq] at hx
      rcases hq with ⟨a, rfl⟩
      rw [Int.mul_ediv_cancel_left a hk0] at hx
      by_cases hp : (k : ℤ) ∣ p
      · rcases hp with ⟨b, rfl⟩
        rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left b hk0, G.on_pure hx b]
        by_cases hba : b = a
        · subst hba; simp
        · have hne : (k : ℤ) * b ≠ (k : ℤ) * a := fun h => hba (mul_left_cancel₀ hk0 h)
          rw [ite_eq_right hba, ite_eq_right hne]
      · rw [ite_eq_right hp]
        have hne : p ≠ (k : ℤ) * a := fun h => hp (h ▸ dvd_mul_right _ _)
        rw [ite_eq_right hne]; rfl
    · rw [ite_eq_right hq] at hx
      subst hx
      split_ifs <;> simp
  decompose x := by
    have hk0 : (k : ℤ) ≠ 0 := by omega
    obtain ⟨T, hT⟩ := G.decompose x
    refine ⟨T.image (fun i : ℤ => (k : ℤ) * i), ?_⟩
    rw [Finset.sum_image (fun i _ j _ hij => mul_left_cancel₀ hk0 hij)]
    calc
      ∑ i ∈ T, (if (k : ℤ) ∣ (k : ℤ) * i then G.proj ((k : ℤ) * i / (k : ℤ)) else 0) x
          = ∑ i ∈ T, G.proj i x := Finset.sum_congr rfl fun i _ => by
            rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left i hk0]
      _ = x := hT
  multiply := by
    intro p q x y hx hy
    have hk0 : (k : ℤ) ≠ 0 := by omega
    unfold rescalePart at hx hy ⊢
    by_cases hp : (k : ℤ) ∣ p
    · by_cases hq : (k : ℤ) ∣ q
      · rw [ite_eq_left hp] at hx
        rw [ite_eq_left hq] at hy
        rcases hp with ⟨a, rfl⟩
        rcases hq with ⟨b, rfl⟩
        rw [Int.mul_ediv_cancel_left a hk0] at hx
        rw [Int.mul_ediv_cancel_left b hk0] at hy
        have hpq : (k : ℤ) ∣ (k : ℤ) * a + (k : ℤ) * b := ⟨a + b, by ring⟩
        rw [ite_eq_left hpq]
        have hdiv : ((k : ℤ) * a + (k : ℤ) * b) / (k : ℤ) = a + b := by
          rw [← mul_add, Int.mul_ediv_cancel_left (a + b) hk0]
        rw [hdiv]
        exact G.multiply hx hy
      · rw [ite_eq_right hq] at hy
        rw [hy, mul_zero]
        split_ifs
        · exact (G.fixed_iff _ _).mp (map_zero _)
        · rfl
    · rw [ite_eq_right hp] at hx
      rw [hx, zero_mul]
      split_ifs
      · exact (G.fixed_iff _ _).mp (map_zero _)
      · rfl
  scalar c := by
    unfold rescalePart
    rw [ite_eq_left (dvd_zero _), Int.zero_ediv]
    exact G.scalar c
  positive := by
    intro q x hq hx
    have hk0 : (k : ℤ) ≠ 0 := by omega
    unfold rescalePart at hx
    by_cases hdvd : (k : ℤ) ∣ q
    · rw [ite_eq_left hdvd] at hx
      rcases hdvd with ⟨a, rfl⟩
      rw [Int.mul_ediv_cancel_left a hk0] at hx
      exact G.positive (by nlinarith) hx
    · rw [ite_eq_right hdvd] at hx
      exact hx

theorem rescaleGrading_indexed_eq {H : ℤ → R → Prop}
    (G : Regular.Grading (algebraMap K R) H) (k : ℕ) (hk : 0 < k) :
    (rescaleGrading G k hk).indexed = rescaleIndexed G.indexed k hk := by
  have hsp : (rescaleGrading G k hk).indexed.space = (rescaleIndexed G.indexed k hk).space := by
    funext q
    ext x
    change rescalePart H k q x ↔ x ∈ (if (k : ℤ) ∣ q then G.indexed.space (q / (k : ℤ)) else ⊥)
    unfold rescalePart
    split_ifs <;> simp [Regular.Grading.indexed, Regular.Grading.part]
  cases h1 : (rescaleGrading G k hk).indexed
  cases h2 : rescaleIndexed G.indexed k hk
  rw [h1, h2] at hsp
  simp only [IndexedAlgebra.mk.injEq]
  exact hsp

theorem rescale_pairingAt {σ : Type} [Fintype σ] {H : ℤ → R → Prop} {r : σ → R} {N : ℕ}
    (hpair : Regular.PairingAt K r H N) (k : ℕ) (hk : 0 < k) :
    Regular.PairingAt K r (rescalePart H k) (k * N) := by
  have hk0 : (k : ℤ) ≠ 0 := by omega
  obtain ⟨f, hker, hdeg, hnd⟩ := hpair
  refine ⟨f, hker, ?_, hnd⟩
  intro q x hq hx
  unfold rescalePart at hx
  by_cases hdvd : (k : ℤ) ∣ q
  · rw [ite_eq_left hdvd] at hx
    rcases hdvd with ⟨a, rfl⟩
    rw [Int.mul_ediv_cancel_left a hk0] at hx
    have ha : a ≠ (N : ℤ) := fun h => hq (by rw [h]; push_cast; rfl)
    exact hdeg a x ha hx
  · rw [ite_eq_right hdvd] at hx
    rw [hx, map_zero]

end GradingRescaling

section FaceDegreeCanonicalUnconditional

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-- **UNCONDITIONAL Proposition `prop:cartan` (`ℓ = d`):**
For EVERY opposition-stable face `J ⊆ Δ` (with NO `hbound` hypothesis!), the canonical module
of `cartanFace d J` in the degree grading is generated by a single homogeneous element of
shift `-d(δ_J)`. -/
theorem cartanFace_degree_canonical_unconditional (red : G.Reductive)
    (hJ : OppositionStable d J) :
    ∃ e : Canonical.Omega (faceDegreeGrading d J).indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates e := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  by_cases hfull : J = simpleRoots d.roots
  · subst hfull
    have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
    have ⟨_, _, _, _, hD, hδ, _⟩ := face_full hsp.support p.expansion hinv
    have hdeg0 : d.degree (deltaFace d (simpleRoots d.roots)) = 0 := by
      rw [hδ]; exact d.degree_zero
    rw [hD, hdeg0]
    exact cartanFace_full_degree_canonical d red
  · -- Proper face `J ⊂ simpleRoots d.roots`: `deltaFace d J ≠ 0`, hence `0 < d.degree (deltaFace d J)`.
    have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p.opposes hJ).1
    have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) :=
      d.degree_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
    have hne_zero : faceToΛ d J ⟨deltaFace d J, hδ⟩ ≠ 0 := by
      have hssub : J ⊂ simpleRoots d.roots := Finset.ssubset_iff_subset_ne.mpr ⟨hJ.1, hfull⟩
      obtain ⟨α, hα_sr, hα_notJ⟩ := Finset.exists_of_ssubset hssub
      have hα_out : α ∈ d.roots \ subsystem d J := by
        refine Finset.mem_sdiff.mpr ⟨(mem_simpleRoots.mp hα_sr).1, fun hsub => hα_notJ ?_⟩
        rw [← (subsystem_is_subsystem hsp.support hJ.1).2]
        exact mem_simpleRoots.mpr ⟨hsub, fun b hb c hc =>
          (mem_simpleRoots.mp hα_sr).2 b (subsystem_subset d J hb) c (subsystem_subset d J hc)⟩
      have hpos : 0 < Lattice.pair (deltaFace d J) (d.coroot α) :=
        deltaFace_pair_pos hsp.support hr_nd p.opposes hJ hα_out
      intro h0
      have hδ0 : deltaFace d J = 0 := congrArg Subtype.val h0
      rw [hδ0, zero_pair] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨_, _, hex, _, _⟩ := d.cartan_inputs red
    have hdeg_pos : 0 < d.degree (deltaFace d J) := by
      have hne0 : d.degree (deltaFace d J) ≠ 0 := fun h0 =>
        hne_zero (hex.degree_eq_zero.mp h0)
      omega
    have hdeg_nat_pos : 1 ≤ (d.degree (deltaFace d J)).toNat := by omega
    -- Choose rescaling factor `k = max 1 (D_J d J)` so `D_J d J ≤ k * d(δ_J).toNat`.
    let k : ℕ := max 1 (D_J d J)
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (D_J d J))
    have hD_le_k : D_J d J ≤ k := le_max_right 1 (D_J d J)
    obtain ⟨m, σ, hσ, r, hr⟩ :=
      Free.system_exists (faceDegreeGrading d J) (faceDegree_connected d J red)
    obtain ⟨hchain, N, hpair, hdeg⟩ := cartanFace_degree_pairing d J red hJ hr
    have hcard : Fintype.card σ = D_J d J := by
      have h1 := hr.dimension
      rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
      exact_mod_cast h1.symm
    let Gk := rescaleGrading (faceDegreeGrading d J) k hk
    have hkm_pos : 0 < k * m := Nat.mul_pos hk hr.pos
    have hrk : ∀ i : σ, rescalePart (faceDegreePart d J) k ((k * m : ℕ) : ℤ) (r i) := by
      intro i
      unfold rescalePart
      have hk0 : (k : ℤ) ≠ 0 := by omega
      have hcast : ((k * m : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) := by push_cast; rfl
      rw [hcast, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left (m : ℤ) hk0]
      exact hr.degree i
    have hpairk : Regular.PairingAt K r (rescalePart (faceDegreePart d J) k) (k * N) :=
      rescale_pairingAt hpair k hk
    have hN_le : k * N ≤ (k * m - 1) * Fintype.card σ := by
      rw [hcard, Nat.sub_mul, one_mul]
      have h1 : k * (m * D_J d J) = k * (d.degree (deltaFace d J)).toNat + k * N := by
        rw [hdeg, mul_add]
      have h2 : D_J d J ≤ k * (d.degree (deltaFace d J)).toNat :=
        le_trans hD_le_k (Nat.le_mul_of_pos_right k hdeg_nat_pos)
      have h3 : k * m * D_J d J = k * (m * D_J d J) := mul_assoc k m (D_J d J)
      omega
    let := hr.finite_residue
    obtain ⟨B, hB, w, g, P, b, τ, hwb, hsym⟩ :=
      Free.presentation_of_pairing_at Gk hkm_pos hrk hchain hpairk hN_le
    have hp : (w b : ℤ) + (k : ℤ) * d.degree (deltaFace d J) =
        ((k * m : ℕ) : ℤ) * Fintype.card σ := by
      rw [hwb, hcard]
      have h1 : ((m * D_J d J : ℕ) : ℤ) = ((d.degree (deltaFace d J)).toNat + N : ℕ) :=
        congrArg (Nat.cast : ℕ → ℤ) hdeg
      push_cast at h1 ⊢
      rw [Int.toNat_of_nonneg hdeg_nonneg] at h1
      nlinarith
    have hcan_k := Vertex.Duality.canonical (U := Gk.indexed) P Gk hsym hp
    rw [hcard, rescaleGrading_indexed_eq] at hcan_k
    exact exists_canonical_of_rescaled (faceDegreeGrading d J).indexed hk hcan_k

end FaceDegreeCanonicalUnconditional

/-! ## Part 2: Concrete `HeightFiltration` on `G.FirstExt` & Unconditional `prop:double` -/

section ConcreteDoubleRees

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [IsAlgClosed K] in
/-- `G.extInternal.proj q` commutes with `G.extAction.act g` for every `g : G.Point K`. -/
theorem extInternal_proj_act (g : G.Point K) (q : ℤ) (x : G.FirstExt) :
    G.extInternal.proj q (G.extAction.act g x) = G.extAction.act g (G.extInternal.proj q x) := by
  obtain ⟨T, hT⟩ := G.extInternal.decompose x
  conv_lhs => rw [← hT, map_sum, map_sum]
  conv_rhs => rw [← hT, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hact_hom : G.extAction.act g (G.extInternal.proj i x) ∈ G.extGrading.space i :=
    G.extAction_graded g i _ (G.extInternal.homogeneous i x)
  rw [G.extInternal.on_pure hact_hom q, G.extInternal.on_pure (G.extInternal.homogeneous i x) q]
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- `G.extInternal.proj q` lifted to a `K`-linear map on `Untwist K G.FirstExt`. -/
def untwistExtProj (G : AffineGroup K A) (q : ℕ) :
    Untwist K G.FirstExt →ₗ[K] Untwist K G.FirstExt where
  toFun y := Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) (Untwist.val y))
  map_add' y₁ y₂ := by
    change Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) (Untwist.val y₁ + Untwist.val y₂)) = _
    rw [map_add, map_add]
  map_smul' c y := by
    change Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) (Untwist.val (c • y))) =
      c • Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) (Untwist.val y))
    rw [Untwist.val_smul, extInternal_proj_smul, Untwist.smul_of]

theorem untwistExtProj_equivariant (red : G.Reductive) (q : ℕ) (g : G.Point K)
    (y : Untwist K G.FirstExt) :
    untwistExtProj G q ((G.extUntwist red.smooth).rep.onPoints g y) =
      (G.extUntwist red.smooth).rep.onPoints g (untwistExtProj G q y) := by
  have hrep : ∀ z : Untwist K G.FirstExt,
      (G.extUntwist red.smooth).rep.onPoints g z =
        Untwist.of K G.FirstExt (G.extAction.act g (Untwist.val z)) := fun z => by
    rw [(G.extUntwist red.smooth).act_rep g z]
    exact AlgebraAction.untwist_act G.extAction red.smooth _ g z
  rw [hrep y, hrep (untwistExtProj G q y)]
  change Untwist.of K G.FirstExt
      (G.extInternal.proj (q : ℤ) (Untwist.val (Untwist.of K G.FirstExt (G.extAction.act g (Untwist.val y))))) =
    Untwist.of K G.FirstExt
      (G.extAction.act g (Untwist.val (Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) (Untwist.val y)))))
  rw [Untwist.val_of, Untwist.val_of, extInternal_proj_act]

/-- Concrete instantiation of `HeightFiltration (firstExtNatGrading G)` using `CharTwo`'s
actual representation-theoretic height filtration `d.W (G.extUntwist red.smooth).rep`. -/
def extHeightFiltration (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    HeightFiltration (firstExtNatGrading G) where
  W m :=
    { carrier := {x : G.FirstExt | Untwist.of K G.FirstExt x ∈ d.W (G.extUntwist red.smooth).rep (m : ℤ)}
      zero_mem' := by
        change Untwist.of K G.FirstExt 0 ∈ d.W (G.extUntwist red.smooth).rep (m : ℤ)
        rw [map_zero]
        exact Submodule.zero_mem _
      add_mem' := fun {x y} hx hy => by
        change Untwist.of K G.FirstExt (x + y) ∈ d.W (G.extUntwist red.smooth).rep (m : ℤ)
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      smul_mem' := fun c x hx => by
        change Untwist.of K G.FirstExt (c • x) ∈ d.W (G.extUntwist red.smooth).rep (m : ℤ)
        obtain ⟨r, hr⟩ := square_roots K c
        rw [← hr, ← Untwist.smul_of r x]
        exact Submodule.smul_mem _ r hx }
  mono := fun m n hmn x hx =>
    d.W_mono (G.extUntwist red.smooth).rep (Int.ofNat_le.mpr hmn) hx
  one_mem := by
    change Untwist.of K G.FirstExt 1 ∈ d.W (G.extUntwist red.smooth).rep 0
    rw [map_one]
    exact d.W_one (G.extUntwist red.smooth)
  mul_mem := fun {m n x y} hx hy => by
    change Untwist.of K G.FirstExt (x * y) ∈ d.W (G.extUntwist red.smooth).rep ((m + n : ℕ) : ℤ)
    rw [map_mul, Nat.cast_add]
    exact d.W_mul (G.extUntwist red.smooth) hx hy
  exhaustive := fun x => by
    obtain ⟨m, hm⟩ := d.W_exhaustive (G.extUntwist red.smooth).rep (Untwist.of K G.FirstExt x)
    exact ⟨m.toNat, d.W_mono (G.extUntwist red.smooth).rep (Int.self_le_toNat m) hm⟩
  compat := fun m q x hx => by
    change Untwist.of K G.FirstExt (G.extInternal.proj (q : ℤ) x) ∈
      d.W (G.extUntwist red.smooth).rep (m : ℤ)
    exact (d.split (G.extUntwist red.smooth).rep).level_map
      (d.split (G.extUntwist red.smooth).rep)
      (untwistExtProj G q)
      (fun g y => untwistExtProj_equivariant red q g y)
      hx

/-- Height zero of `extHeightFiltration red d` consists precisely of the scalars `K`. -/
theorem extHeightFiltration_zero (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (x : G.FirstExt) :
    x ∈ (extHeightFiltration red d).W 0 ↔ ∃ c : K, algebraMap K G.FirstExt c = x := by
  let := d.cartan_domain red
  obtain ⟨_, _, hex, hf, _⟩ := d.cartan_inputs red
  obtain ⟨e, _, _, _, _, _, _, _⟩ := d.ext_graded red
  change Untwist.of K G.FirstExt x ∈ d.W (G.extUntwist red.smooth).rep 0 ↔ _
  rw [e.W_zero_iff hex hf (Untwist.of K G.FirstExt x)]
  constructor
  · rintro ⟨r, hr⟩
    rw [Untwist.algebraMap_eq] at hr
    exact ⟨r ^ 2, (Untwist.of K G.FirstExt).injective hr⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨r, hr⟩ := square_roots K c
    exact ⟨r, by rw [Untwist.algebraMap_eq, hr]⟩

/-- **Target-filtration identification on `G.T`**: transporting `extHeightFiltration red d`
along `φ = canonicalSplittingAlgClosed red` agrees identically with `CharTwo`'s independent
representation-theoretic height filtration `d.W (G.tateUntwist red.smooth).rep` on `G.T`. -/
theorem extHeightFiltration_onTarget_eq_tateW (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (m : ℕ) (y : G.T) :
    y ∈ (extHeightFiltration red d).onTarget (canonicalSplittingAlgClosed red) m ↔
      Untwist.of K G.T y ∈ d.W (G.tateUntwist red.smooth).rep (m : ℤ) := by
  let φ := canonicalSplittingAlgClosed red
  have hφ := canonicalSplittingAlgClosed_spec red
  have hext_act : ∀ (g : G.Point K) (z : Untwist K G.FirstExt),
      (G.extUntwist red.smooth).rep.onPoints g z =
        Untwist.of K G.FirstExt (G.extAction.act g (Untwist.val z)) := fun g z => by
    rw [(G.extUntwist red.smooth).act_rep g z]
    exact AlgebraAction.untwist_act G.extAction red.smooth _ g z
  have htate_act : ∀ (g : G.Point K) (z : Untwist K G.T),
      (G.tateUntwist red.smooth).rep.onPoints g z =
        Untwist.of K G.T (G.tateAction.act g (Untwist.val z)) := fun g z => by
    rw [(G.tateUntwist red.smooth).act_rep g z]
    exact AlgebraAction.untwist_act G.tateAction red.smooth _ g z
  let fwd : Untwist K G.FirstExt →ₗ[K] Untwist K G.T := (Untwist.extend φ.toAlgHom).toLinearMap
  let bwd : Untwist K G.T →ₗ[K] Untwist K G.FirstExt := (Untwist.extend φ.symm.toAlgHom).toLinearMap
  have hfwd_eq : ∀ (g : G.Point K) (z : Untwist K G.FirstExt),
      fwd ((G.extUntwist red.smooth).rep.onPoints g z) =
        (G.tateUntwist red.smooth).rep.onPoints g (fwd z) := fun g z => by
    rw [hext_act, htate_act]
    change Untwist.of K G.T (φ (G.extAction.act g (Untwist.val z))) =
      Untwist.of K G.T (G.tateAction.act g (φ (Untwist.val z)))
    congr 1
    exact (AlgebraAction.Equivariant.on_act hφ.equivariant.forward g (Untwist.val z)).symm
  have hbwd_eq : ∀ (g : G.Point K) (z : Untwist K G.T),
      bwd ((G.tateUntwist red.smooth).rep.onPoints g z) =
        (G.extUntwist red.smooth).rep.onPoints g (bwd z) := fun g z => by
    rw [hext_act, htate_act]
    change Untwist.of K G.FirstExt (φ.symm (G.tateAction.act g (Untwist.val z))) =
      Untwist.of K G.FirstExt (G.extAction.act g (φ.symm (Untwist.val z)))
    congr 1
    exact (AlgebraAction.Equivariant.on_act hφ.equivariant.backward g (Untwist.val z)).symm
  constructor
  · intro hy
    have h1 := (d.split (G.extUntwist red.smooth).rep).level_map
      (d.split (G.tateUntwist red.smooth).rep) fwd hfwd_eq hy
    change Untwist.of K G.T (φ (φ.symm y)) ∈ d.W (G.tateUntwist red.smooth).rep (m : ℤ) at h1
    rwa [AlgEquiv.apply_symm_apply] at h1
  · intro hy
    exact (d.split (G.tateUntwist red.smooth).rep).level_map
      (d.split (G.extUntwist red.smooth).rep) bwd hbwd_eq hy

/-- **UNCONDITIONAL Proposition `prop:double` (Double Rees Isomorphism on `G`):**
Explicit `K[z][t]`-algebra isomorphism identifying the double Rees algebra of `G.tateRees`
for `G`'s actual height filtration `extHeightFiltration red d` with
`Polynomial (extHeightFiltration red d).heightRees`. -/
def prop_double_equiv (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    let hφ := canonicalSplittingAlgClosed_spec red
    let H := extHeightFiltration red d
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := tateDoubleReesPolyPolyAlgebra hφ H
    Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)] tateDoubleRees hφ H :=
  groupDoubleReesEquiv (canonicalSplittingAlgClosed_spec red) (extHeightFiltration red d)

/-- **UNCONDITIONAL Proposition `prop:double` (Freeness over `K[z][t]`):**
`tateDoubleRees` for `G`'s actual height filtration `extHeightFiltration red d` is a free
`K[z][t]`-module. -/
theorem prop_double_free (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    let hφ := canonicalSplittingAlgClosed_spec red
    let H := extHeightFiltration red d
    letI := tateDoubleReesPolyPolyAlgebra hφ H
    Module.Free (Polynomial (Polynomial K)) (tateDoubleRees hφ H) :=
  groupDoubleRees_free (canonicalSplittingAlgClosed_spec red) (extHeightFiltration red d)

/-- **UNCONDITIONAL Proposition `prop:double` (`eq:bifiltration`):**
`gr_F (W_m) ≃ₗ[K] W_m` for `G`'s actual height filtration `extHeightFiltration red d`. -/
def prop_double_bifiltration (red : G.Reductive) {F : G.Flag} (d : F.Data) (m : ℕ) :
    (extHeightFiltration red d).grFHeight (canonicalSplittingAlgClosed red) m ≃ₗ[K]
      (extHeightFiltration red d).W m :=
  groupBifiltrationEquiv (φ := canonicalSplittingAlgClosed red) (extHeightFiltration red d) m

/-- **UNCONDITIONAL Proposition `prop:double` (`eq:row`):**
`(F^q ∩ W_m) / (F^q ∩ W_{m-1}) ≃ₗ[K] (W_m / W_{m-1})_{deg ≥ q}` for `G`'s actual height
filtration `extHeightFiltration red d`. -/
def prop_double_row (red : G.Reductive) {F : G.Flag} (d : F.Data) (m q : ℕ) :
    let φ := canonicalSplittingAlgClosed red
    let H := extHeightFiltration red d
    let S : Submodule K G.T :=
      ((firstExtNatGrading G).inducedFilt φ q).restrictScalars K ⊓ H.onTarget φ m
    let T : Submodule K S :=
      (((firstExtNatGrading G).inducedFilt φ q).restrictScalars K ⊓ H.onTargetPrev φ m).comap
        S.subtype
    (S ⧸ T) ≃ₗ[K] H.rowDegGe q m :=
  groupRowEquiv (φ := canonicalSplittingAlgClosed red) (extHeightFiltration red d) q m

end ConcreteDoubleRees

/-! ## Part 3: Unconditional Discharge of `hJ_hom` in `TangentAndRees.lean` (`prop:tangent`) -/

section PolynomialRootHelper

/-- Helper: over any infinite field `K`, a polynomial linear combination of vectors in a
`K`-vector space `M` that vanishes at every `c : Kˣ` has every coefficient equal to `0`. -/
theorem coeff_eq_zero_of_sum_units_smul_eq_zero {K : Type} [Field K] [Infinite K]
    {M : Type*} [AddCommGroup M] [Module K M] (N : ℕ) (v : ℕ → M)
    (h : ∀ c : Kˣ, ∑ q ∈ Finset.range N, (c : K) ^ q • v q = 0) :
    ∀ q < N, v q = 0 := by
  intro q hq
  let b := Module.Basis.ofVectorSpace K M
  apply b.repr.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  let P : Polynomial K := ∑ r ∈ Finset.range N, Polynomial.monomial r (b.coord i (v r))
  have hP0 : P = 0 := by
    by_contra hne
    have hset : ({x : K | x ≠ 0} : Set K) = Set.univ \ {0} := by
      ext x; simp
    have hinf : Set.Infinite {x : K | x ≠ 0} := by
      rw [hset]
      exact (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (0 : K))
    have hsub : {x : K | x ≠ 0} ⊆ (P.roots.toFinset : Set K) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      let c : Kˣ := Units.mk0 x hx
      have hc : Polynomial.evalRingHom (c : K) P = 0 := by
        dsimp only [P]
        rw [map_sum]
        have hlin : b.coord i (∑ r ∈ Finset.range N, (c : K) ^ r • v r) = 0 := by
          rw [h c, map_zero]
        rw [map_sum] at hlin
        rw [← hlin]
        refine Finset.sum_congr rfl fun r _ => ?_
        change Polynomial.eval (c : K) (Polynomial.monomial r (b.coord i (v r))) = _
        rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
      exact hc
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  have hcoeff : Polynomial.lcoeff K q P = 0 := by rw [hP0, map_zero]
  dsimp only [P] at hcoeff
  rw [map_sum, Finset.sum_eq_single q] at hcoeff
  · change (Polynomial.monomial q (b.coord i (v q))).coeff q = 0 at hcoeff
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hcoeff
    exact hcoeff
  · intro r _ hrq
    change (Polynomial.monomial r (b.coord i (v r))).coeff q = 0
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hrq.symm]
  · intro hnot; exact (hnot (Finset.mem_range.mpr hq)).elim

end PolynomialRootHelper

section DilationStability

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

/-- Scalar dilation on `G.Q = MvPolynomial G.Index K` sending `X i ↦ c • X i`. -/
def polyDilation (c : Kˣ) : G.Q →ₐ[K] G.Q :=
  MvPolynomial.aeval (fun i : G.Index => MvPolynomial.C (c : K) * MvPolynomial.X i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polyDilation_X (c : Kˣ) (i : G.Index) :
    polyDilation G c (MvPolynomial.X i) = MvPolynomial.C (c : K) * MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polyDilation_C (c : Kˣ) (a : K) :
    polyDilation G c (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.aeval_C _ a

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polyDilation_homogeneous (c : Kˣ) {q : ℕ} {p : G.Q} (hp : p.IsHomogeneous q) :
    polyDilation G c p = (c : K) ^ q • p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = q := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  dsimp only [polyDilation]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  change MvPolynomial.C (p.coeff d) *
      (d.prod fun i e => (MvPolynomial.C (c : K) * MvPolynomial.X i) ^ e) =
    MvPolynomial.C ((c : K) ^ q) * (MvPolynomial.C (p.coeff d) * d.prod fun i e => MvPolynomial.X i ^ e)
  have hprod : (d.prod fun i e => (MvPolynomial.C (c : K) * MvPolynomial.X i) ^ e) =
      MvPolynomial.C ((c : K) ^ q) * (d.prod fun i e => MvPolynomial.X i ^ e) := by
    unfold Finsupp.prod
    simp_rw [mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polyDilation_mul (c₁ c₂ : Kˣ) (p : G.Q) :
    polyDilation G (c₁ * c₂) p = polyDilation G c₁ (polyDilation G c₂ p) := by
  have h : polyDilation G (c₁ * c₂) = (polyDilation G c₁).comp (polyDilation G c₂) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, polyDilation_X, polyDilation_X, map_mul, polyDilation_C,
      polyDilation_X, Units.val_mul, map_mul]
    ring
  exact congrFun (congrArg DFunLike.coe h) p

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem polyDilation_one (p : G.Q) : polyDilation G 1 p = p := by
  have h : polyDilation G 1 = AlgHom.id K G.Q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [polyDilation_X, AlgHom.id_apply, Units.val_one, map_one, one_mul]
  exact congrFun (congrArg DFunLike.coe h) p

theorem polyDilation_equations_radical (c : Kˣ) :
    G.polyD.equations.radical ≤ RingHom.ker (G.polyD.restrict.comp (polyDilation G c)) := by
  apply radical_le_ker _ _ G.polyD.cone_reduced
  refine le_trans (le_of_eq G.polyD.equations_variables) ?_
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply]
  have hhom : (G.polyD.d (MvPolynomial.X i)).IsHomogeneous 2 := by
    change (G.model.der (MvPolynomial.X i)).IsHomogeneous 2
    rw [G.model.der_X]
    exact G.model.quad_homogeneous _
  rw [polyDilation_homogeneous G c hhom, map_smul, Differential.restrict_boundary, smul_zero]

/-- The canonical `Kˣ`-dilation automorphism on `G.Cone` acting by `c ^ q` on `G.coneDegree q`. -/
def coneDilation (c : Kˣ) : G.Cone ≃ₐ[K] G.Cone :=
  let toHom (u : Kˣ) : G.Cone →ₐ[K] G.Cone :=
    Ideal.Quotient.liftₐ G.polyD.equations.radical (G.polyD.restrict.comp (polyDilation G u))
      (fun _ hp => polyDilation_equations_radical G u hp)
  AlgEquiv.ofAlgHom (toHom c) (toHom c⁻¹)
    (AlgHom.ext fun y => by
      obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
      change G.polyD.restrict (polyDilation G c (polyDilation G c⁻¹ p)) = G.polyD.restrict p
      rw [← polyDilation_mul, mul_inv_cancel, polyDilation_one])
    (AlgHom.ext fun y => by
      obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
      change G.polyD.restrict (polyDilation G c⁻¹ (polyDilation G c p)) = G.polyD.restrict p
      rw [← polyDilation_mul, inv_mul_cancel, polyDilation_one])

theorem coneDilation_restrict (c : Kˣ) (p : G.Q) :
    coneDilation G c (G.polyD.restrict p) = G.polyD.restrict (polyDilation G c p) := rfl

theorem coneDilation_coneDegree (c : Kˣ) {q : ℕ} {y : G.Cone} (hy : y ∈ G.coneDegree q) :
    coneDilation G c y = (c : K) ^ q • y := by
  rcases hy with ⟨p, hp, rfl⟩
  change coneDilation G c (G.polyD.restrict p) = (c : K) ^ q • G.polyD.restrict p
  rw [coneDilation_restrict, polyDilation_homogeneous G c
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp), map_smul]

theorem coneDilation_mul (c₁ c₂ : Kˣ) (y : G.Cone) :
    coneDilation G (c₁ * c₂) y = coneDilation G c₁ (coneDilation G c₂ y) := by
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  rw [coneDilation_restrict, coneDilation_restrict, coneDilation_restrict, polyDilation_mul]

theorem coneDilation_one (y : G.Cone) : coneDilation G 1 y = y := by
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  rw [coneDilation_restrict, polyDilation_one]

/-- Over an infinite field `K`, the defining radical ideal `G.polyD.equations.radical` is
homogeneous in `G.Q`, so `G.Cone` inherits canonical homogeneous projections `coneProj G q`. -/
theorem polyD_equations_radical_homogeneous [Infinite K] {p : G.Q}
    (hp : p ∈ G.polyD.equations.radical) (q : ℕ) :
    MvPolynomial.homogeneousComponent q p ∈ G.polyD.equations.radical := by
  let N := p.totalDegree + 1
  by_cases hq : q < N
  · have hsum : ∀ c : Kˣ,
        ∑ r ∈ Finset.range N, (c : K) ^ r • G.polyD.restrict (MvPolynomial.homogeneousComponent r p) = 0 := by
      intro c
      have hdecomp : p = ∑ r ∈ Finset.range N, MvPolynomial.homogeneousComponent r p :=
        (MvPolynomial.sum_homogeneousComponent p).symm
      have h0 : G.polyD.restrict (polyDilation G c p) = 0 :=
        polyDilation_equations_radical G c hp
      rw [← h0]
      conv_rhs => rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [polyDilation_homogeneous G c (MvPolynomial.homogeneousComponent_isHomogeneous r p), map_smul]
    have hq0 := coeff_eq_zero_of_sum_units_smul_eq_zero N
      (fun r => G.polyD.restrict (MvPolynomial.homogeneousComponent r p)) hsum q hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
  · have hzero : MvPolynomial.homogeneousComponent q p = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero q p (by omega)
    rw [hzero]
    exact Ideal.zero_mem _

/-- Canonical degree-`q` projection on `G.Cone` over any infinite field `K`. -/
def coneProj [Infinite K] (q : ℕ) : G.Cone →ₗ[K] G.Cone :=
  Submodule.liftQ (G.polyD.equations.radical.restrictScalars K)
    (G.polyD.restrict.toLinearMap.comp (MvPolynomial.homogeneousComponent q))
    (fun p hp => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (polyD_equations_radical_homogeneous G hp q))

theorem coneProj_restrict [Infinite K] (q : ℕ) (p : G.Q) :
    coneProj G q (G.polyD.restrict p) = G.polyD.restrict (MvPolynomial.homogeneousComponent q p) := rfl

theorem coneProj_mem_coneDegree [Infinite K] (q : ℕ) (y : G.Cone) :
    coneProj G q y ∈ G.coneDegree q := by
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  rw [coneProj_restrict]
  exact ⟨MvPolynomial.homogeneousComponent q p, MvPolynomial.homogeneousComponent_mem q p, rfl⟩

theorem coneProj_on_coneDegree [Infinite K] (q r : ℕ) {y : G.Cone} (hy : y ∈ G.coneDegree r) :
    coneProj G q y = if q = r then y else 0 := by
  rcases hy with ⟨p, hp, rfl⟩
  change coneProj G q (G.polyD.restrict p) = if q = r then G.polyD.restrict p else 0
  rw [coneProj_restrict]
  have hhom : p.IsHomogeneous r := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
  by_cases hqr : q = r
  · subst hqr
    rw [ite_eq_left rfl, MvPolynomial.homogeneousComponent_of_mem hp, ite_eq_left rfl]
  · rw [ite_eq_right hqr, MvPolynomial.homogeneousComponent_eq_zero' q p (fun d hd => by
      have hdeg : Finsupp.degree d = r := by
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using
          hhom (MvPolynomial.mem_support_iff.mp hd)
      rw [hdeg]
      exact Ne.symm hqr), map_zero]

theorem coneProj_decompose [Infinite K] (y : G.Cone) :
    ∃ N : ℕ, ∑ q ∈ Finset.range N, coneProj G q y = y := by
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  refine ⟨p.totalDegree + 1, ?_⟩
  simp_rw [coneProj_restrict]
  rw [← map_sum, MvPolynomial.sum_homogeneousComponent]

theorem coneProj_evalExt [Infinite K] (red : G.Reductive) (q : ℕ) (x : G.FirstExt) :
    coneProj G q (evalExt red x) = evalExt red (G.extInternal.proj (q : ℤ) x) := by
  obtain ⟨S, hS⟩ := extInternal_decompose_nat x
  conv_lhs => rw [← hS, map_sum, map_sum]
  have hterm : ∀ r : ℕ,
      coneProj G q (evalExt red (G.extInternal.proj (r : ℤ) x)) =
        if q = r then evalExt red (G.extInternal.proj (r : ℤ) x) else 0 := fun r =>
    coneProj_on_coneDegree G q r
      ((red.extEvaluation_degree r _).mpr (extInternal_proj_mem_FirstExtq r x))
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  by_cases hqS : q ∈ S
  · rw [Finset.sum_ite_eq S q, ite_eq_left hqS]
  · rw [Finset.sum_ite_eq S q, ite_eq_right hqS]
    have h0 : G.extInternal.proj (q : ℤ) x = 0 := by
      conv_lhs => rw [← hS]
      rw [map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [G.extInternal.on_pure (G.extInternal.homogeneous (r : ℤ) x) (q : ℤ),
        ite_eq_right (fun h : (q : ℤ) = (r : ℤ) => hqS ((Int.ofNat.inj h) ▸ hr))]
    rw [h0, map_zero]

/-- Concrete homogeneity predicate for an ideal `J : Ideal G.Cone`: every `y ∈ J` decomposes
into homogeneous components in `G.coneDegree q` all lying in `J`. -/
def IsHomogeneousConeIdeal (J : Ideal G.Cone) : Prop :=
  ∀ y ∈ J, ∃ (N : ℕ) (f : ℕ → G.Cone),
    (∀ q < N, f q ∈ G.coneDegree q ∧ f q ∈ J) ∧ y = ∑ q ∈ Finset.range N, f q

/-- Concrete `Kˣ`-dilation stability predicate for an ideal `J : Ideal G.Cone`. -/
def IsDilationStableConeIdeal (J : Ideal G.Cone) : Prop :=
  ∀ (c : Kˣ) (y : G.Cone), y ∈ J → coneDilation G c y ∈ J

theorem isDilationStableConeIdeal_iff_comap (J : Ideal G.Cone) :
    IsDilationStableConeIdeal G J ↔
      ∀ c : Kˣ, J.comap (coneDilation G c).toRingHom = J := by
  constructor
  · intro h c
    ext y
    constructor
    · intro hy
      have h1 := h c⁻¹ (coneDilation G c y) hy
      rwa [← coneDilation_mul, inv_mul_cancel, coneDilation_one] at h1
    · exact fun hy => h c y hy
  · intro h c y hy
    change y ∈ J.comap (coneDilation G c).toRingHom
    rwa [h c]

/-- Over any infinite field `K`, `IsDilationStableConeIdeal G J` implies `coneProj G q y ∈ J`
for every `y ∈ J` and every `q : ℕ`. -/
theorem coneProj_mem_of_dilationStable [Infinite K] {J : Ideal G.Cone}
    (hJ : IsDilationStableConeIdeal G J) {y : G.Cone} (hy : y ∈ J) (q : ℕ) :
    coneProj G q y ∈ J := by
  obtain ⟨N, hN⟩ := coneProj_decompose G y
  let M := max N (q + 1)
  have hM : ∑ r ∈ Finset.range M, coneProj G r y = y := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left N (q + 1)))]
    · exact hN
    · intro r _ hrN
      conv_lhs => rw [← hN]
      rw [map_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [coneProj_on_coneDegree G r s (coneProj_mem_coneDegree G s y),
        ite_eq_right (fun h : r = s => hrN (h ▸ hs))]
  let qK : G.Cone →ₗ[K] (G.Cone ⧸ J.restrictScalars K) := (J.restrictScalars K).mkQ
  have hsum : ∀ c : Kˣ,
      ∑ r ∈ Finset.range M, (c : K) ^ r • qK (coneProj G r y) = 0 := by
    intro c
    have hc : qK (coneDilation G c y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (J.restrictScalars K)).mpr (hJ c y hy)
    rw [← hc]
    conv_rhs => rw [← hM, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coneDilation_coneDegree G c (coneProj_mem_coneDegree G r y), map_smul]
  have hq0 := coeff_eq_zero_of_sum_units_smul_eq_zero M
    (fun r => qK (coneProj G r y)) hsum q (lt_of_lt_of_le (Nat.lt_succ_self q) (le_max_right N (q + 1)))
  exact (Submodule.Quotient.mk_eq_zero (J.restrictScalars K)).mp hq0

/-- Over any infinite field `K`, an ideal `J : Ideal G.Cone` is `Kˣ`-dilation-stable if and only
if it is homogeneous (`IsHomogeneousConeIdeal G J`). -/
theorem isDilationStable_iff_isHomogeneous [Infinite K] (J : Ideal G.Cone) :
    IsDilationStableConeIdeal G J ↔ IsHomogeneousConeIdeal G J := by
  constructor
  · intro hJ y hy
    obtain ⟨N, hN⟩ := coneProj_decompose G y
    exact ⟨N, fun q => coneProj G q y,
      fun q _ => ⟨coneProj_mem_coneDegree G q y, coneProj_mem_of_dilationStable G hJ hy q⟩,
      hN.symm⟩
  · intro hJ c y hy
    obtain ⟨N, f, hf, rfl⟩ := hJ y hy
    rw [map_sum]
    refine Ideal.sum_mem J fun q hq => ?_
    have hqN : q < N := Finset.mem_range.mp hq
    rw [coneDilation_coneDegree G c (hf q hqN).1]
    exact (J.restrictScalars K).smul_mem ((c : K) ^ q) (hf q hqN).2

/-- **UNCONDITIONAL discharge of `hJ_hom`** over any infinite field `K`:
Every `IsDilationStableConeIdeal` pulls back under `evalExt red` to a `G.extInternal`-homogeneous
ideal of `G.FirstExt`. -/
theorem homogeneous_of_dilationStable [Infinite K] (red : G.Reductive) {J : Ideal G.Cone}
    (hJ : IsDilationStableConeIdeal G J) :
    ∀ x ∈ J.comap (evalExt red).toRingHom,
      ∀ q : ℕ, G.extInternal.proj (q : ℤ) x ∈ J.comap (evalExt red).toRingHom := by
  intro x hx q
  change evalExt red (G.extInternal.proj (q : ℤ) x) ∈ J
  rw [← coneProj_evalExt G red q x]
  exact coneProj_mem_of_dilationStable G hJ hx q

omit [Algebra.FiniteType K A] in
/-- Restricted square scales quadratically: `G.rsq (c • x) = (c ^ 2) • G.rsq x`. -/
theorem rsq_smul (c : K) (x : G.lie) : G.rsq (c • x) = (c ^ 2) • G.rsq x := by
  apply Subtype.ext
  change (c • x.val) * (c • x.val) = (c ^ 2) • (x.val * x.val)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

omit [Algebra.FiniteType K A] in
theorem rsq_smul_zero (c : K) {x : G.lie} (hx : G.rsq x = 0) : G.rsq (c • x) = 0 := by
  rw [rsq_smul, hx, smul_zero]

/-- Evaluating at `c • x` equals precomposing evaluation at `x` with `coneDilation G c`. -/
theorem coneEval_smul (c : Kˣ) (x : G.lie) (hx : G.rsq x = 0) (y : G.Cone) :
    coneEval ((c : K) • x) (rsq_smul_zero G (c : K) hx) y =
      coneEval x hx (coneDilation G c y) := by
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  rw [coneDilation_restrict, coneEval_poly, coneEval_poly]
  have h : G.model.atVector ((c : K) • x) = (G.model.atVector x).comp (polyDilation G c) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, polyDilation_X, map_mul, Restricted.atVector_C, Restricted.atVector_X,
      Restricted.atVector_X, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact congrFun (congrArg DFunLike.coe h) p

/-- The vanishing ideal in `G.Cone` of a subset `S ⊆ {v : G.lie // G.rsq v = 0}`. -/
def coneVanishingIdeal (S : Set {v : G.lie // G.rsq v = 0}) : Ideal G.Cone where
  carrier := {y | ∀ v ∈ S, coneEval v.1 v.2 y = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy v hv := by rw [map_add, hx v hv, hy v hv, add_zero]
  smul_mem' a y hy v hv := by rw [smul_eq_mul, map_mul, hy v hv, mul_zero]

theorem mem_coneVanishingIdeal (S : Set {v : G.lie // G.rsq v = 0}) (y : G.Cone) :
    y ∈ coneVanishingIdeal G S ↔ ∀ v ∈ S, coneEval v.1 v.2 y = 0 := Iff.rfl

theorem coneVanishingIdeal_isRadical (S : Set {v : G.lie // G.rsq v = 0}) :
    (coneVanishingIdeal G S).IsRadical := by
  rintro y ⟨n, hn⟩ v hv
  have h0 : (coneEval v.1 v.2 y) ^ n = 0 := by rw [← map_pow]; exact hn v hv
  exact eq_zero_of_pow_eq_zero h0

/-- Stability of a subset of the nullcone under `Kˣ`-scaling. -/
def IsScalingStableConeSubset (S : Set {v : G.lie // G.rsq v = 0}) : Prop :=
  ∀ (c : Kˣ) (v : {v : G.lie // G.rsq v = 0}), v ∈ S →
    (⟨(c : K) • v.1, rsq_smul_zero G (c : K) v.2⟩ : {v : G.lie // G.rsq v = 0}) ∈ S

/-- **UNCONDITIONAL**: The vanishing ideal of ANY `Kˣ`-scaling-stable subset of `N(K)` is
`IsDilationStableConeIdeal`. -/
theorem coneVanishingIdeal_dilationStable {S : Set {v : G.lie // G.rsq v = 0}}
    (hS : IsScalingStableConeSubset G S) :
    IsDilationStableConeIdeal G (coneVanishingIdeal G S) := by
  intro c y hy v hv
  rw [← coneEval_smul G c v.1 v.2 y]
  exact hy ⟨(c : K) • v.1, rsq_smul_zero G (c : K) v.2⟩ (hS c v hv)

/-- The `G(K)`-adjoint orbit of a restricted-square-zero vector `x : G.lie`. -/
def coneOrbitSet (x : G.lie) (hx : G.rsq x = 0) : Set {v : G.lie // G.rsq v = 0} :=
  {v | ∃ g : G.Point K, (⟨localAd g x, by rw [localAd_sq, hx, map_zero]⟩ :
    {v : G.lie // G.rsq v = 0}) = v}

/-- The vanishing ideal in `G.Cone` of the orbit `G(K) · x` (i.e., of its Zariski closure). -/
def orbitClosureIdeal (x : G.lie) (hx : G.rsq x = 0) : Ideal G.Cone :=
  coneVanishingIdeal G (coneOrbitSet G x hx)

/-- **UNCONDITIONAL**: For ANY `x : G.lie` (`G.rsq x = 0`) that admits a `G(K)`-scaling action
(`∀ c : Kˣ, ∃ g : G.Point K, localAd g x = (c : K) • x`), the vanishing ideal of `G · x` in
`G.Cone` is `IsDilationStableConeIdeal`. -/
theorem orbitClosureIdeal_dilationStable_of_scaling {x : G.lie} (hx : G.rsq x = 0)
    (hscale : ∀ c : Kˣ, ∃ g : G.Point K, localAd g x = (c : K) • x) :
    IsDilationStableConeIdeal G (orbitClosureIdeal G x hx) := by
  apply coneVanishingIdeal_dilationStable G
  rintro c v ⟨h, hh⟩
  obtain ⟨g, hg⟩ := hscale c
  refine ⟨h * g, Subtype.ext ?_⟩
  have hh' : localAd h x = v.1 := congrArg Subtype.val hh
  change localAd (h * g) x = (c : K) • v.1
  rw [localAd_mul, hg, map_smul, hh']

/-- **UNCONDITIONAL**: For ANY `G(K)`-stable subset `S ⊆ N(K)` whose elements each possess a
`G(K)`-scaling action, its vanishing ideal `coneVanishingIdeal G S` is `IsDilationStableConeIdeal`. -/
theorem coneVanishingIdeal_dilationStable_of_G_stable_scaling
    {S : Set {v : G.lie // G.rsq v = 0}}
    (hG : ∀ (g : G.Point K) (v : {v : G.lie // G.rsq v = 0}), v ∈ S →
      (⟨localAd g v.1, by rw [localAd_sq, v.2, map_zero]⟩ : {v : G.lie // G.rsq v = 0}) ∈ S)
    (hscale : ∀ v ∈ S, ∀ c : Kˣ, ∃ g : G.Point K, localAd g v.1 = (c : K) • v.1) :
    IsDilationStableConeIdeal G (coneVanishingIdeal G S) := by
  apply coneVanishingIdeal_dilationStable G
  intro c v hv
  obtain ⟨g, hg⟩ := hscale v hv c
  have hmem := hG g v hv
  have heq : (⟨(c : K) • v.1, rsq_smul_zero G (c : K) v.2⟩ : {v : G.lie // G.rsq v = 0}) =
      ⟨localAd g v.1, by rw [localAd_sq, v.2, map_zero]⟩ := Subtype.ext hg.symm
  rwa [heq]

/-- The `K`-point zero locus in `N(K)` of an ideal `J : Ideal G.Cone`. -/
def coneZeroSet (J : Ideal G.Cone) : Set {v : G.lie // G.rsq v = 0} :=
  {v | ∀ y ∈ J, coneEval v.1 v.2 y = 0}

/-- Every `K`-algebra character `f : G.Cone →ₐ[K] K` is evaluation `coneEval v hv` at a unique
point `v ∈ N(K)`. -/
theorem exists_coneEval_of_algHom (f : G.Cone →ₐ[K] K) :
    ∃ (v : G.lie) (hv : G.rsq v = 0), f = coneEval v hv := by
  let v : G.lie := ∑ i : G.Index, f (G.polyD.restrict (MvPolynomial.X i)) • G.lieBasis i
  have hat : G.model.atVector v = f.comp G.polyD.restrict := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, Restricted.atVector_X]
    change G.lieBasis.coord i v = _
    dsimp only [v]
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.coord_apply, G.lieBasis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  have hv : G.rsq v = 0 := by
    rw [← G.cone_equations v, hat]
    intro p hp
    rw [RingHom.mem_ker, AlgHom.comp_apply]
    have h0 : G.polyD.restrict p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [h0, map_zero]
  refine ⟨v, hv, ?_⟩
  apply AlgHom.ext
  intro y
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
  rw [coneEval_poly, hat, AlgHom.comp_apply]

/-- Over an algebraically closed field `K`, EVERY radical ideal `J : Ideal G.Cone` equals the
vanishing ideal of its `K`-points `coneZeroSet G J` (Hilbert Nullstellensatz via
`Vertex.vanishes_iff_radical`). -/
theorem radical_eq_coneVanishingIdeal [IsAlgClosed K] {J : Ideal G.Cone} (hJ : J.IsRadical) :
    J = coneVanishingIdeal G (coneZeroSet G J) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  ext y
  rw [mem_coneVanishingIdeal]
  constructor
  · exact fun hy v hv => hv y hy
  · intro hvan
    rw [← hJ.radical]
    refine (Vertex.vanishes_iff_radical K J y).mp fun f hf => ?_
    obtain ⟨v, hv, rfl⟩ := exists_coneEval_of_algHom G f
    exact hvan ⟨v, hv⟩ (fun z hz => hf hz)

/-- **UNCONDITIONAL Nullstellensatz criterion (`[IsAlgClosed K]`):**
EVERY radical ideal `J : Ideal G.Cone` whose `K`-point locus `coneZeroSet G J` is stable under
`Kˣ`-scaling is `IsDilationStableConeIdeal` (and hence homogeneous). -/
theorem radical_dilationStable_of_scalingStable_zeroSet [IsAlgClosed K] {J : Ideal G.Cone}
    (hJ : J.IsRadical) (hS : IsScalingStableConeSubset G (coneZeroSet G J)) :
    IsDilationStableConeIdeal G J := by
  rw [radical_eq_coneVanishingIdeal G hJ]
  exact coneVanishingIdeal_dilationStable G hS

/-- **UNCONDITIONAL Nullstellensatz criterion for `G`-stable radical ideals (`[IsAlgClosed K]`):**
Every `G`-stable radical ideal `J : Ideal G.Cone` whose `K`-points each possess a `G(K)`-scaling
action is `IsDilationStableConeIdeal`. -/
theorem radical_dilationStable_of_G_stable_scaling [IsAlgClosed K] {J : Ideal G.Cone}
    (hJ : J.IsRadical)
    (hG : ∀ g : G.Point K, J.comap (actN g).toRingHom = J)
    (hscale : ∀ v ∈ coneZeroSet G J, ∀ c : Kˣ, ∃ g : G.Point K, localAd g v.1 = (c : K) • v.1) :
    IsDilationStableConeIdeal G J := by
  apply radical_dilationStable_of_scalingStable_zeroSet G hJ
  intro c v hv
  obtain ⟨g, hg⟩ := hscale v hv c
  intro y hy
  have hact : actN g⁻¹ y ∈ J := by
    change y ∈ J.comap (actN g⁻¹).toRingHom
    rwa [hG g⁻¹]
  have heq : coneEval ((c : K) • v.1) (rsq_smul_zero G (c : K) v.2) y =
      coneEval v.1 v.2 (actN g⁻¹ y) := by
    obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective y
    rw [coneEval_poly, actN, Hom.pullN_restrict, coneEval_poly, Hom.pullQ_eval_atVector]
    change G.model.atVector ((c : K) • v.1) p = G.model.atVector (localAd g v.1) p
    rw [hg]
  rw [heq]
  exact hv (actN g⁻¹ y) hact

/-- Concrete instantiation: for EVERY cascade parameter `r : d.CascadeParameters`, the orbit
closure ideal `orbitClosureIdeal G r.X hx` of the cascade nilpotent `r.X` is unconditionally
`IsDilationStableConeIdeal` (using the cascade cocharacter `d.η`). -/
theorem cascade_orbitClosureIdeal_dilationStable [IsAlgClosed K] (red : G.Reductive)
    {F : G.Flag} (d : F.Data) (r : d.CascadeParameters) (hx : G.rsq r.X = 0) :
    IsDilationStableConeIdeal G (orbitClosureIdeal G r.X hx) := by
  apply orbitClosureIdeal_dilationStable_of_scaling G hx
  intro c
  obtain ⟨s, hs⟩ := square_roots K (c : K)
  have hs0 : s ≠ 0 := fun h0 => Units.ne_zero c (by rw [← hs, h0, zero_pow (by decide)])
  let z : Kˣ := Units.mk0 s hs0
  refine ⟨(F.T.τ (cocharacter d.η z))⁻¹, ?_⟩
  have hsc := (r.formulas red).scale z
  simpa only [z, Units.val_mk0, hs] using hsc

/-! ### `hJ_hom`-free Proposition `prop:tangent` for every dilation-stable `psiIdeal red φ I_Z` -/

section PropTangentUnconditional

variable [Infinite K] {G} (red : G.Reductive) {φ : G.FirstExt ≃ₐ[K] G.T}

/-- **Equation `eq:orbit-symbol` (Part 1), `hJ_hom`-free**:
For any radical `I_Z : Ideal G.Involutions` whose corresponding cone ideal `psiIdeal red φ I_Z`
is `Kˣ`-dilation-stable, `FZ I_Z q = A_Z ∩ n_Z^q`. -/
theorem FZ_eq_inter_nZ_pow_of_dilationStable (hφ : IsSplitting G red φ)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ : IsDilationStableConeIdeal G (psiIdeal red φ I_Z))
    (q : ℕ) (z : AZ I_Z) :
    z ∈ FZ I_Z q ↔ z.val ∈ (nZ I_Z) ^ q :=
  FZ_eq_inter_nZ_pow red hφ hI (homogeneous_of_dilationStable G red hJ) q z

/-- **Equation `eq:orbit-symbol` (Part 2), `hJ_hom`-free**:
`gr_F A_Z ≃ₐ[K] A_{Z₀}` for any radical `I_Z` with `psiIdeal red φ I_Z` dilation-stable. -/
def grFZEquivAZ₀_of_dilationStable (hφ : IsSplitting G red φ)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ : IsDilationStableConeIdeal G (psiIdeal red φ I_Z)) :
    Symbol.Gr (FZ I_Z) ≃ₐ[K] AZ₀ red φ I_Z :=
  grFZEquivAZ₀ red hφ hI (homogeneous_of_dilationStable G red hJ)

/-- **Constant Rees algebra on `Z` (`prop:tangent` + `eq:constant`), `hJ_hom`-free**:
`Polynomial A_{Z₀} ≃ₐ[Polynomial K] Family.Rees K (FZ I_Z)`. -/
def constantReesZEquiv_of_dilationStable (hφ : IsSplitting G red φ)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ : IsDilationStableConeIdeal G (psiIdeal red φ I_Z)) :
    letI := NatGrading.polyAlgebra K (AZ₀ red φ I_Z)
    Polynomial (AZ₀ red φ I_Z) ≃ₐ[Polynomial K] Family.Rees K (FZ I_Z) :=
  constantReesZEquiv red hφ hI (homogeneous_of_dilationStable G red hJ)

/-- **Square-zero nilpotents in `gr_{n_Z} k[Z]` (`prop:tangent`), `hJ_hom`-free**:
Every nilpotent element of `Symbol.Gr (Symbol.adic (nZ I_Z))` satisfies `x ^ 2 = 0`. -/
theorem tangentConeZ_nilpotent_sq_zero_of_dilationStable (hφ : IsSplitting G red φ)
    {I_Z : Ideal G.Involutions} (hI : I_Z.IsRadical)
    (hJ : IsDilationStableConeIdeal G (psiIdeal red φ I_Z))
    {x : Symbol.Gr (Symbol.adic (nZ I_Z))} (hx : IsNilpotent x) :
    x ^ 2 = 0 :=
  tangentConeZ_nilpotent_sq_zero red hφ hI (homogeneous_of_dilationStable G red hJ) hx

end PropTangentUnconditional

end DilationStability

/-! ## Part 4: Unconditional Wiring of `cor:normalcone` to `G.Involutions` -/

section NormalConeInvolution

private def grEquivOfFilteredAlgEquiv {K R S : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (W : ℕ → Ideal R) (V : ℕ → Ideal S)
    [Symbol.Filtration W] [Symbol.Filtration V] (e : R ≃ₐ[K] S)
    (hW : ∀ (q : ℕ) (x : R), x ∈ W q ↔ e x ∈ V q) :
    Symbol.Gr W ≃ₐ[K] Symbol.Gr V := by
  have hV : ∀ (q : ℕ) (y : S), y ∈ V q ↔ e.symm y ∈ W q := fun q y => by
    have h := hW q (e.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  let fwd : Symbol.Gr W →ₐ[K] Symbol.Gr V :=
    { toRingHom := Symbol.mapGr e.toRingHom (fun q x hx => (hW q x).mp hx)
      commutes' := fun c => by
        rw [Symbol.gr_algebraMap, Symbol.gr_algebraMap]
        exact (Symbol.mapGr_term (W := W) (V := V) e.toRingHom
          (fun q x hx => (hW q x).mp hx) (Symbol.mem_zero W _)).trans
          (Symbol.term_congr V (e.commutes c)) }
  let bwd : Symbol.Gr V →ₐ[K] Symbol.Gr W :=
    { toRingHom := Symbol.mapGr e.symm.toRingHom (fun q y hy => (hV q y).mp hy)
      commutes' := fun c => by
        rw [Symbol.gr_algebraMap, Symbol.gr_algebraMap]
        exact (Symbol.mapGr_term (W := V) (V := W) e.symm.toRingHom
          (fun q y hy => (hV q y).mp hy) (Symbol.mem_zero V _)).trans
          (Symbol.term_congr W (e.symm.commutes c)) }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro z
    induction z using Symbol.gr_induction V with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | hom q y hy =>
      change fwd (bwd (Symbol.term V q y hy)) = Symbol.term V q y hy
      have h1 : bwd (Symbol.term V q y hy) = Symbol.term W q (e.symm y) ((hV q y).mp hy) :=
        Symbol.mapGr_term (W := V) (V := W) e.symm.toRingHom _ hy
      have h2 : fwd (Symbol.term W q (e.symm y) ((hV q y).mp hy)) =
          Symbol.term V q (e (e.symm y)) ((hW q _).mp ((hV q y).mp hy)) :=
        Symbol.mapGr_term (W := W) (V := V) e.toRingHom _ ((hV q y).mp hy)
      rw [h1, h2]
      exact Symbol.term_congr V (e.apply_symm_apply y)
  · apply AlgHom.ext; intro z
    induction z using Symbol.gr_induction W with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | hom q x hx =>
      change bwd (fwd (Symbol.term W q x hx)) = Symbol.term W q x hx
      have h1 : fwd (Symbol.term W q x hx) = Symbol.term V q (e x) ((hW q x).mp hx) :=
        Symbol.mapGr_term (W := W) (V := V) e.toRingHom _ hx
      have h2 : bwd (Symbol.term V q (e x) ((hW q x).mp hx)) =
          Symbol.term W q (e.symm (e x)) ((hV q _).mp ((hW q x).mp hx)) :=
        Symbol.mapGr_term (W := V) (V := W) e.symm.toRingHom _ ((hW q x).mp hx)
      rw [h1, h2]
      exact Symbol.term_congr W (e.symm_apply_apply x)

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- `Highest.involutionMaximal G ≠ ⊤` because evaluation at `1 : G.Point K` kills it. -/
theorem involutionMaximal_ne_top (G : AffineGroup K A) :
    Highest.involutionMaximal G ≠ ⊤ := by
  intro htop
  have h1 : (1 : G.Involutions) ∈ Highest.involutionMaximal G := by
    rw [htop]; exact Submodule.mem_top
  let ev1 : G.Involutions →ₐ[K] K := involutionEval (1 : G.Point K) (one_pow 2)
  have hle : Highest.involutionMaximal G ≤ RingHom.ker ev1.toRingHom := by
    rw [Highest.involutionMaximal, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change involutionEval (1 : G.Point K) (one_pow 2) (Inversion.restrict G.σ a) = 0
    rw [involutionEval_restrict]
    exact ha
  have h0 : ev1 1 = 0 := hle h1
  rw [map_one] at h0
  exact one_ne_zero h0

/-- Canonical graded isomorphism `Symbol.Gr (subFilt n_I A_I) ≃ₐ[K] Symbol.Gr G.F` induced by
`red.tateEvaluation : G.T ≃ₐ[K] A_I` and `mem_F_iff_evalT_mem_involutionMaximal_pow`. -/
def grSubFiltEquivGrF (red : G.Reductive) :
    Symbol.Gr (subFilt (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants)
      ≃ₐ[K] Symbol.Gr G.F :=
  (grEquivOfFilteredAlgEquiv G.F
    (subFilt (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants)
    red.tateEvaluation
    (fun q x => by
      change x ∈ G.F q ↔ (red.tateEvaluation x).val ∈ (Highest.involutionMaximal G) ^ q
      rw [← evalT_eq_tateEvaluation red x]
      exact mem_F_iff_evalT_mem_involutionMaximal_pow red q x)).symm

omit [IsAlgClosed K] in
theorem grSubFiltEquivGrF_symm_term (red : G.Reductive) {q : ℕ} {x : G.T} (hx : x ∈ G.F q) :
    (grSubFiltEquivGrF red).symm (Symbol.term G.F q x hx) =
      Symbol.term (subFilt (Highest.involutionMaximal G)
        (G.involutionAction red.smooth).firstInvariants) q (red.tateEvaluation x)
        (by
          change (red.tateEvaluation x).val ∈ (Highest.involutionMaximal G) ^ q
          rw [← evalT_eq_tateEvaluation red x]
          exact evalT_mem_involutionMaximal_pow_of_mem_F hx) :=
  Symbol.mapGr_term (W := G.F)
    (V := subFilt (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants)
    red.tateEvaluation.toRingHom _ hx

/-- Canonical `K`-algebra isomorphism `Symbol.Gr (subFilt n_I A_I) ≃ₐ[K] G.FirstExt`. -/
def grSubFiltEquivExt (red : G.Reductive) :
    Symbol.Gr (subFilt (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants)
      ≃ₐ[K] G.FirstExt :=
  (grSubFiltEquivGrF red).trans red.extSymbol

omit [IsAlgClosed K] in
theorem grSubFilt_isDomain (red : G.Reductive) :
    IsDomain (Symbol.Gr (subFilt (Highest.involutionMaximal G)
      (G.involutionAction red.smooth).firstInvariants)) := by
  let _ : IsDomain G.FirstExt :=
    ((Direct.theoremAFields K).at_group G red).cohomology_ring.domain
  exact Function.Injective.isDomain (grSubFiltEquivExt red).toRingHom
    (grSubFiltEquivExt red).injective

private def tangentConeToReduced (red : G.Reductive) :
    Highest.TangentCone G red.smooth →ₐ[K] Highest.ReducedTangentCone G red.smooth :=
  Ideal.Quotient.liftₐ (Highest.involutionInitialIdeal G red.smooth)
    (Ideal.Quotient.mkₐ K (Highest.involutionInitialIdeal G red.smooth).radical)
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hp))

/-- Canonical surjective `K`-algebra map `gr_{n_I} k[I] →ₐ[K] k[N]` from the tangent cone of `I`
at `1` to the reduced restricted nullcone `G.Cone`, with kernel equal to `nilradical`. -/
def grAdicToCone (red : G.Reductive) :
    Symbol.Gr (Symbol.adic (Highest.involutionMaximal G)) →ₐ[K] G.Cone :=
  (Highest.reducedTangentConeEquiv G red).toAlgHom.comp
    ((tangentConeToReduced red).comp (Highest.tangentConeEquiv G red.smooth).symm.toAlgHom)

theorem grAdicToCone_tangentConeMap (red : G.Reductive) (p : G.Q) :
    grAdicToCone red (Highest.tangentConeMap G p) = G.polyD.restrict p := by
  have hsymm : (Highest.tangentConeEquiv G red.smooth).symm (Highest.tangentConeMap G p) =
      Ideal.Quotient.mk (Highest.involutionInitialIdeal G red.smooth) p := by
    apply (Highest.tangentConeEquiv G red.smooth).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change Highest.reducedTangentConeEquiv G red
    (tangentConeToReduced red
      ((Highest.tangentConeEquiv G red.smooth).symm (Highest.tangentConeMap G p))) = _
  rw [hsymm]
  exact Highest.reducedTangentConeEquiv_mk G red p

theorem grAdicToCone_surjective (red : G.Reductive) :
    Function.Surjective (grAdicToCone red) := by
  intro c
  obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective c
  exact ⟨Highest.tangentConeMap G p, grAdicToCone_tangentConeMap red p⟩

theorem ker_grAdicToCone (red : G.Reductive) :
    RingHom.ker (grAdicToCone red).toRingHom =
      nilradical (Symbol.Gr (Symbol.adic (Highest.involutionMaximal G))) := by
  ext y
  rw [RingHom.mem_ker, mem_nilradical]
  constructor
  · intro hy
    obtain ⟨p, rfl⟩ := Highest.tangentConeMap_surjective G red.smooth y
    change grAdicToCone red (Highest.tangentConeMap G p) = 0 at hy
    rw [grAdicToCone_tangentConeMap red p] at hy
    have hp : p ∈ G.polyD.equations.radical := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [← Highest.involutionInitialIdeal_radical_eq G red] at hp
    rcases hp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_pow]
    rw [← Highest.ker_tangentConeMap G red.smooth] at hk
    exact hk
  · intro hnil
    have hred : IsReduced G.Cone := G.polyD.cone_reduced
    exact (hnil.map (grAdicToCone red).toRingHom).eq_zero

/-- **Key commutative square**: `grAdicToCone red ∘ grIncl = evalExt red ∘ grSubFiltEquivExt red`. -/
theorem grAdicToCone_comp_grIncl (red : G.Reductive)
    (z : Symbol.Gr (subFilt (Highest.involutionMaximal G)
      (G.involutionAction red.smooth).firstInvariants)) :
    grAdicToCone red
      (grIncl (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants z) =
      evalExt red (grSubFiltEquivExt red z) := by
  have hmain : ∀ w : Symbol.Gr G.F,
      grAdicToCone red
        (grIncl (Highest.involutionMaximal G) (G.involutionAction red.smooth).firstInvariants
          ((grSubFiltEquivGrF red).symm w)) =
        evalExt red (red.extSymbol w) := by
    intro w
    induction w using Symbol.gr_induction G.F with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, map_add, hu, hv]
    | hom q b hb =>
      obtain ⟨a, ha, rfl⟩ := Symbol.mem_F.mp hb
      rw [grSubFiltEquivGrF_symm_term red (Symbol.cls_mem_F ha), grIncl_term]
      have hval : (red.tateEvaluation (Symbol.cls G.σ.toRingHom a)).val = Inversion.restrict G.σ a.val :=
        red.tateEvaluation_fixed a
      have hmem : (red.tateEvaluation (Symbol.cls G.σ.toRingHom a)).val ∈
          Symbol.adic (Highest.involutionMaximal G) q := by
        change (red.tateEvaluation (Symbol.cls G.σ.toRingHom a)).val ∈ (Highest.involutionMaximal G) ^ q
        rw [← evalT_eq_tateEvaluation red]
        exact evalT_mem_involutionMaximal_pow_of_mem_F (Symbol.cls_mem_F ha)
      have hterm_eq : Symbol.term (Symbol.adic (Highest.involutionMaximal G)) q
          (red.tateEvaluation (Symbol.cls G.σ.toRingHom a)).val hmem =
          Highest.tangentConeMap G (G.initial red.smooth a.val ha) := by
        rw [Highest.tangentConeMap_initial G red.smooth ha]
        exact Symbol.term_congr (Symbol.adic (Highest.involutionMaximal G)) hval
      rw [hterm_eq, grAdicToCone_tangentConeMap red]
      rw [evalExt_apply, red.extEvaluation_poly, red.extSymbol_formula q a ha, Differential.eval_cls]
      rfl
  obtain ⟨w, rfl⟩ := (grSubFiltEquivGrF red).symm.surjective z
  have hgr_eq : grSubFiltEquivExt red ((grSubFiltEquivGrF red).symm w) = red.extSymbol w := by
    change red.extSymbol (grSubFiltEquivGrF red ((grSubFiltEquivGrF red).symm w)) = _
    rw [AlgEquiv.apply_symm_apply]
  rw [hgr_eq]
  exact hmain w

private theorem mk'_pow_eq {R : Type*} [CommRing R] {M : Submonoid R}
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization M S]
    (u : R) (s : M) (k : ℕ) :
    (IsLocalization.mk' S u s) ^ k = IsLocalization.mk' S (u ^ k) (s ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    exact (map_one (algebraMap R S)).symm.trans (IsLocalization.mk'_one S 1).symm
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, ← IsLocalization.mk'_mul]

/-- **UNCONDITIONAL Corollary `cor:normalcone` on `G.Involutions`:**
For EVERY connected reductive group `G` over an algebraically closed field `K` of characteristic
two, let `n = Highest.involutionMaximal G` and `A = (G.involutionAction red.smooth).firstInvariants`.
Then:
1. `reesSAtT K n A` is a free module over the DVR `(R_A)_{(t_A)}`.
2. `tangentConeGeneric K n A` is finite over `FractionRing (Symbol.Gr (subFilt n A))` of rank
   `Module.finrank (FractionRing A) (FractionRing G.Involutions)`.
3. The reduced generic tangent cone `T_gen ⧸ nilradical T_gen` is isomorphic as a
   `FractionRing (Symbol.Gr (subFilt n A))`-algebra to `FractionRing G.Cone`, with the exact
   same rank `2 ^ (d.D - d.f) = Module.finrank (FractionRing A) (FractionRing G.Involutions)`.
4. Consequently, `tangentConeGeneric K n A` is **unconditionally reduced** (`IsReduced`)! -/
theorem cor_normalcone_involution_generically_reduced (red : G.Reductive) :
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
    IsReduced (tangentConeGeneric K n A_I) := by
  classical
  let n := Highest.involutionMaximal G
  let A_I := (G.involutionAction red.smooth).firstInvariants
  obtain ⟨⟨F⟩, hF⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hF F
  have hdeg_d := d.degrees red
  obtain ⟨r⟩ := hdeg_d.existence
  obtain ⟨hn_r, hx_r, o, _, hconc_g, hconc_l⟩ := hdeg_d.both r (r.negative red)
  let _ : IsDomain G.Involutions := o.group.domain
  let _ : IsDomain G.Cone := o.lie.domain
  let _ : IsDomain G.FirstExt := ((Direct.theoremAFields K).at_group G red).cohomology_ring.domain
  let _ : IsDomain G.T := Function.Injective.isDomain G.evalT.toRingHom (evalT_injective red)
  let _ : IsDomain A_I := Subalgebra.isDomain A_I
  let _ : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let _ : IsDomain (Symbol.Gr (subFilt n A_I)) := grSubFilt_isDomain red
  let _ : (Ideal.span ({Family.t K (subFilt n A_I)} : Set (reesA K n A_I))).IsPrime :=
    span_t_isPrime n A_I
  let _ := reesSAtTAlgebraOverAAtT (K := K) n A_I
  let _ := fracSAlgebraOverFracA A_I
  let _ := tangentConeGenericAlgebra (K := K) n A_I
  have hsq : ∀ s : G.Involutions, s ^ 2 ∈ A_I :=
    fun s => AlgebraAction.squares_le (G.involutionAction red.smooth) (sq_mem K s)
  have hmain := cor_normalcone_generically_reduced (K := K) (S := G.Involutions)
    n (involutionMaximal_ne_top G) A_I hsq
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.2 ?_⟩
  -- Step A: `Module.finrank (FractionRing A_I) (FractionRing G.Involutions) = 2 ^ (d.D - d.f)`.
  have hdeg_group : Module.finrank (FractionRing A_I) (FractionRing G.Involutions) = 2 ^ (d.D - d.f) := by
    have hmid : Degree.degree (AlgebraAction.OrbitRow.middle red.tateEvaluation.toAlgHom).toRingHom
        o.group.middle_injective = 2 ^ (d.D - d.f) := hconc_g.degree.fields.2.2.2.1
    have hval_inj : Function.Injective A_I.val.toRingHom := Subtype.val_injective
    have hcomp := Degree.degree_comp red.tateEvaluation.toRingHom red.tateEvaluation.injective
      A_I.val.toRingHom hval_inj
    rw [Degree.degree_bijective red.tateEvaluation.toRingHom red.tateEvaluation.injective
      red.tateEvaluation.surjective, one_mul] at hcomp
    have heq : Degree.degree A_I.val.toRingHom hval_inj = 2 ^ (d.D - d.f) := by
      rw [hcomp]
      exact (Degree.degree_congr _ _ o.group.middle_injective (fun _ => rfl)).trans hmid
    rw [← heq]
    unfold Degree.degree Degree.rank
    have halg : Degree.fieldMap A_I.val.toRingHom hval_inj =
        algebraMap (FractionRing A_I) (FractionRing G.Involutions) := by
      apply IsFractionRing.ringHom_ext (A := A_I)
      intro a
      rw [Degree.fieldMap_apply A_I.val.toRingHom hval_inj a, fracS_algebraMap_eq A_I a]
      rfl
    exact congrArg (fun f : FractionRing A_I →+* FractionRing G.Involutions =>
      letI := f.toAlgebra; Module.finrank (FractionRing A_I) (FractionRing G.Involutions)) halg.symm
  -- Step B: Equip `FractionRing G.Cone` with the `FractionRing (Symbol.Gr (subFilt n A_I))`-algebra
  -- structure via `evalExt red ∘ grSubFiltEquivExt red` and compute its finrank = `2 ^ (d.D - d.f)`.
  let gMap : Symbol.Gr (subFilt n A_I) →+* G.Cone :=
    (evalExt red).toRingHom.comp (grSubFiltEquivExt red).toRingHom
  have hgMap_inj : Function.Injective gMap :=
    (evalExt_injective red).comp (grSubFiltEquivExt red).injective
  let fMap : FractionRing (Symbol.Gr (subFilt n A_I)) →+* FractionRing G.Cone :=
    Degree.fieldMap gMap hgMap_inj
  let _ : Algebra (FractionRing (Symbol.Gr (subFilt n A_I))) (FractionRing G.Cone) := fMap.toAlgebra
  have hdeg_cone :
      Module.finrank (FractionRing (Symbol.Gr (subFilt n A_I))) (FractionRing G.Cone) =
        2 ^ (d.D - d.f) := by
    have hmid : Degree.degree (AlgebraAction.OrbitRow.middle red.extEvaluation.toAlgHom).toRingHom
        o.lie.middle_injective = 2 ^ (d.D - d.f) := hconc_l.degree.fields.2.2.2.1
    have hcomp := Degree.degree_comp (grSubFiltEquivExt red).toRingHom
      (grSubFiltEquivExt red).injective (evalExt red).toRingHom (evalExt_injective red)
    rw [Degree.degree_bijective (grSubFiltEquivExt red).toRingHom
      (grSubFiltEquivExt red).injective (grSubFiltEquivExt red).surjective, one_mul] at hcomp
    change Degree.degree gMap hgMap_inj = 2 ^ (d.D - d.f)
    rw [← hcomp]
    exact (Degree.degree_congr (evalExt red).toRingHom (evalExt_injective red)
      o.lie.middle_injective (fun _ => rfl)).trans hmid
  -- Step C: Construct the `FractionRing (Symbol.Gr (subFilt n A_I))`-algebra isomorphism
  -- `(tangentConeGeneric K n A_I) ⧸ nilradical _ ≃ₐ FractionRing G.Cone` via `grAdicToCone red`.
  let Fgr := FractionRing (Symbol.Gr (subFilt n A_I))
  let Tgen := tangentConeGeneric K n A_I
  let M_gr : Submonoid (Symbol.Gr (Symbol.adic n)) :=
    (nonZeroDivisors (Symbol.Gr (subFilt n A_I))).map (grIncl n A_I).toMonoidHom
  let liftRing : Tgen →+* FractionRing G.Cone :=
    IsLocalization.lift (M := M_gr)
      (g := (algebraMap G.Cone (FractionRing G.Cone)).comp (grAdicToCone red).toRingHom)
      (fun s => by
        rcases s.property with ⟨v, hv, hvs⟩
        have hval : grAdicToCone red s.val = gMap v := by
          rw [← hvs]
          exact grAdicToCone_comp_grIncl red v
        change IsUnit (algebraMap G.Cone (FractionRing G.Cone) (grAdicToCone red s.val))
        rw [hval]
        have hgv0 : gMap v ≠ 0 := fun h0 =>
          nonZeroDivisors.ne_zero hv (hgMap_inj (h0.trans (map_zero gMap).symm))
        exact IsLocalization.map_units (FractionRing G.Cone)
          ⟨gMap v, mem_nonZeroDivisors_of_ne_zero hgv0⟩)
  have hlift_alg : ∀ x : Symbol.Gr (Symbol.adic n),
      liftRing (algebraMap (Symbol.Gr (Symbol.adic n)) Tgen x) =
        algebraMap G.Cone (FractionRing G.Cone) (grAdicToCone red x) :=
    fun x => IsLocalization.lift_eq _ x
  have hlift_mk' : ∀ (u : Symbol.Gr (Symbol.adic n)) (v : nonZeroDivisors (Symbol.Gr (subFilt n A_I))),
      algebraMap G.Cone (FractionRing G.Cone) (grAdicToCone red u) =
        algebraMap G.Cone (FractionRing G.Cone) (gMap v.val) *
          liftRing (IsLocalization.mk' (M := M_gr) Tgen u ⟨grIncl n A_I v.val, ⟨v.val, v.property, rfl⟩⟩) := by
    intro u v
    have hspec := (IsLocalization.lift_mk'_spec (M := M_gr) (S := Tgen)
      (g := (algebraMap G.Cone (FractionRing G.Cone)).comp (grAdicToCone red).toRingHom)
      _ u (liftRing (IsLocalization.mk' (M := M_gr) Tgen u
        ⟨grIncl n A_I v.val, ⟨v.val, v.property, rfl⟩⟩))
      ⟨grIncl n A_I v.val, ⟨v.val, v.property, rfl⟩⟩).mp rfl
    change algebraMap G.Cone (FractionRing G.Cone) (grAdicToCone red u) =
      algebraMap G.Cone (FractionRing G.Cone) (grAdicToCone red (grIncl n A_I v.val)) * _ at hspec
    rwa [grAdicToCone_comp_grIncl red v.val] at hspec
  have hlift_comm : ∀ q : Fgr,
      liftRing (algebraMap Fgr Tgen q) = algebraMap Fgr (FractionRing G.Cone) q := by
    have hcomp : liftRing.comp (algebraMap Fgr Tgen) = algebraMap Fgr (FractionRing G.Cone) := by
      apply IsFractionRing.ringHom_ext (A := Symbol.Gr (subFilt n A_I))
      intro z
      rw [RingHom.comp_apply, tangentConeGeneric_algebraMap_eq n A_I z, hlift_alg,
        grAdicToCone_comp_grIncl red z]
      exact (Degree.fieldMap_apply gMap hgMap_inj z).symm
    exact fun q => RingHom.congr_fun hcomp q
  let φ_gen : Tgen →ₐ[Fgr] FractionRing G.Cone :=
    { toRingHom := liftRing
      commutes' := hlift_comm }
  have hsurj : Function.Surjective φ_gen := by
    intro y
    obtain ⟨c₁, c₂, hc₂, rfl⟩ := IsFractionRing.div_surjective G.Cone y
    have hc₂0 : c₂ ≠ 0 := nonZeroDivisors.ne_zero hc₂
    obtain ⟨e₂, he₂⟩ := evalExt_sq_mem_range red c₂
    let v : Symbol.Gr (subFilt n A_I) := (grSubFiltEquivExt red).symm e₂
    have hgv : gMap v = c₂ ^ 2 := by
      change evalExt red (grSubFiltEquivExt red ((grSubFiltEquivExt red).symm e₂)) = c₂ ^ 2
      rw [AlgEquiv.apply_symm_apply, he₂]
    have hv0 : v ≠ 0 := fun h0 =>
      pow_ne_zero 2 hc₂0 (by rw [← hgv, h0, map_zero])
    obtain ⟨u, hu⟩ := grAdicToCone_surjective red (c₁ * c₂)
    let t : Tgen := IsLocalization.mk' (M := M_gr) Tgen u
      ⟨grIncl n A_I v, ⟨v, mem_nonZeroDivisors_of_ne_zero hv0, rfl⟩⟩
    refine ⟨t, ?_⟩
    have hc₂F : algebraMap G.Cone (FractionRing G.Cone) c₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective G.Cone (FractionRing G.Cone))).mpr hc₂0
    have hmul := hlift_mk' u ⟨v, mem_nonZeroDivisors_of_ne_zero hv0⟩
    rw [hu, hgv, map_mul, map_pow] at hmul
    change liftRing t = algebraMap G.Cone (FractionRing G.Cone) c₁ /
      algebraMap G.Cone (FractionRing G.Cone) c₂
    apply mul_left_cancel₀ (pow_ne_zero 2 hc₂F)
    rw [← hmul]
    field_simp [hc₂F]
  have hker : RingHom.ker φ_gen.toRingHom = nilradical Tgen := by
    ext t
    rw [RingHom.mem_ker, mem_nilradical]
    constructor
    · intro ht
      obtain ⟨⟨u, ⟨_, ⟨v, hv, rfl⟩⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (S := Tgen) M_gr t
      have ht_eq : t = IsLocalization.mk' (M := M_gr) Tgen u ⟨grIncl n A_I v, ⟨v, hv, rfl⟩⟩ :=
        hmk.symm
      rw [ht_eq] at ht ⊢
      have hmul := hlift_mk' u ⟨v, hv⟩
      change liftRing (IsLocalization.mk' (M := M_gr) Tgen u ⟨grIncl n A_I v, ⟨v, hv, rfl⟩⟩) = 0 at ht
      rw [ht, mul_zero] at hmul
      have hu0 : grAdicToCone red u = 0 :=
        IsFractionRing.injective G.Cone (FractionRing G.Cone) (hmul.trans (map_zero _).symm)
      have hunil : IsNilpotent u := by
        rw [← mem_nilradical, ← ker_grAdicToCone red, RingHom.mem_ker]
        exact hu0
      rcases hunil with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [mk'_pow_eq (M := M_gr) (S := Tgen) u ⟨grIncl n A_I v, ⟨v, hv, rfl⟩⟩ k, hk,
        IsLocalization.mk'_zero]
    · intro hnil
      exact (hnil.map φ_gen.toRingHom).eq_zero
  let eRed : (Tgen ⧸ nilradical Tgen) ≃ₐ[Fgr] FractionRing G.Cone :=
    (Ideal.quotientEquivAlgOfEq Fgr hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  rw [eRed.toLinearEquiv.finrank_eq, hdeg_cone, hdeg_group]

end NormalConeInvolution

end
end CharTwo.ExtensionA204.FaceAndDoubleRees

-- Part 1 axioms
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_space_mul
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_irrelevant
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_torsion
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_homogeneous
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_supported
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_cycles
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleIndexed_incoming
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleLocalCohomEquiv_cls
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.exists_canonical_of_rescaled
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescaleGrading_indexed_eq
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rescale_pairingAt
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cartanFace_degree_canonical_unconditional

-- Part 2 axioms
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extInternal_proj_act
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.untwistExtProj_equivariant
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration_zero
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration_onTarget_eq_tateW
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_equiv
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_free
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_bifiltration
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_row

-- Part 3 axioms
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coeff_eq_zero_of_sum_units_smul_eq_zero
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_X
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_C
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_homogeneous
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_mul
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_one
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyDilation_equations_radical
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneDilation
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneDilation_restrict
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneDilation_coneDegree
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneDilation_mul
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneDilation_one
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.polyD_equations_radical_homogeneous
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_restrict
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_mem_coneDegree
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_on_coneDegree
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_decompose
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_evalExt
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.isDilationStableConeIdeal_iff_comap
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneProj_mem_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.isDilationStable_iff_isHomogeneous
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.homogeneous_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rsq_smul
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.rsq_smul_zero
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneEval_smul
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.mem_coneVanishingIdeal
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneVanishingIdeal_isRadical
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneVanishingIdeal_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.orbitClosureIdeal_dilationStable_of_scaling
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.coneVanishingIdeal_dilationStable_of_G_stable_scaling
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.exists_coneEval_of_algHom
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.radical_eq_coneVanishingIdeal
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.radical_dilationStable_of_scalingStable_zeroSet
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.radical_dilationStable_of_G_stable_scaling
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cascade_orbitClosureIdeal_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.FZ_eq_inter_nZ_pow_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grFZEquivAZ₀_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.constantReesZEquiv_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.tangentConeZ_nilpotent_sq_zero_of_dilationStable

-- Part 4 axioms
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.involutionMaximal_ne_top
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grSubFiltEquivGrF
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grSubFiltEquivGrF_symm_term
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grSubFiltEquivExt
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grSubFilt_isDomain
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grAdicToCone_tangentConeMap
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grAdicToCone_surjective
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.ker_grAdicToCone
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grAdicToCone_comp_grIncl
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cor_normalcone_involution_generically_reduced
