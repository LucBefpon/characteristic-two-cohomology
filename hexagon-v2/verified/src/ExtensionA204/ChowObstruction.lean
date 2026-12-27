import CharTwo.ConeGrading
import CharTwo.ExamplePGL2ClassGroup
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Tower
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# `𝔸¹`-contraction, stable non-isomorphism for `PGL₂`, and the Chow obstruction (`lem:chow`)

This file formalizes three unconditional theorem groups for the 6th criterion of Theorem D
(`thm:exponential`) and Lemma `lem:chow` in `cohomology.tex` (L321–344, L2468–2509, L2574–2608):

1. **Abstract variety isomorphism, stable abstract isomorphism (`× 𝔸ʲ`), and `𝔸¹`-contractibility**:
   - `AbstractVarietyIso`, `StableAbstractVarietyIso`, `A1Contractible`.
   - `abstractVarietyIso_implies_stable`: `I ≃ₐ N → ∃ j, I[T₁,…,Tⱼ] ≃ₐ N[T₁,…,Tⱼ]`.
   - `a1Contractible_of_retract`, `a1Contractible_of_equiv`, `a1Contractible_of_mvPolynomial`.
   - `a1Contractible_of_natGraded` and its instantiation `cone_a1Contractible` for every
     finite-type affine group `G` over a field `K` of characteristic `2`.
   - `stableAbstractVarietyIso_implies_a1Contractible`:
     `StableAbstractVarietyIso K G → A1Contractible K G.Involutions`.

2. **Unconditional stable non-isomorphism for `PGL₂` over every characteristic-2 field `K`**:
   - `nonPrincipal_invertible_extends_to_mvPolynomial` and `mvPolynomial_not_ringEquiv_ufd`.
   - `pgl2_not_stableRingIso` and `pgl2_not_stableAbstractVarietyIso`:
     for every `[Field K] [CharP K 2]` and every `j : ℕ`,
     `MvPolynomial (Fin j) (PGL2.group K).Involutions` is NOT isomorphic (even as a ring) to
     `MvPolynomial (Fin j) (PGL2.group K).Cone`.

3. **Lemma `lem:chow`: the smooth threefold `D = {s ∈ K : s² = ℓ(s)}` and split octonions `K ⊕ Kj`**:
   - Explicit 4-dimensional purely inseparable algebra/field `InsepQuartic F a b = F(√a, √b)`,
     together with a concrete existence construction over `F = FractionRing (MvPolynomial (Fin 2) k)`
     for every field `k` of characteristic `2`.
   - Smoothness everywhere (`chowPoly_pderiv_zero`), explicit geometric isomorphism to `𝔸³`
     (`chowThreefold_iso_A3_of_roots`, `chowThreefold_geom_iso_A3`), and the parity obstruction
     at infinity (`chowThreefold_infinity_no_odd_degree_point`: every finite extension `E / F`
     carrying a point of `s² = 0` at infinity has even degree `[E : F]`).
   - Split octonions `SplitOct K = K × K` (`K ⊕ K j`) with norm `u² + ℓ(u v)`, trace `ℓ(v)`,
     and involutory shears `g_s(u + v j) = (u + v s) + v j`: preservation of trace, norm,
     and polar bilinear form; identification of the polar radical on the 7-dimensional trace-zero
     space `V = ker tr` with the unit line `F · 1`; explicit Cayley–Dickson split-octonion
     multiplication `octMul` (composition, quadratic, and alternative laws) for which `g_s` is
     an involutory algebra automorphism (`g_s ∈ G₂`); and functor-of-points plus scheme-theoretic
     transversality at the reduced origin `{0}`.
-/

namespace CharTwo.ExtensionA204.ChowObstruction

noncomputable section

set_option autoImplicit false

open MvPolynomial

/-! ### Internal helper tactic for polynomial identities in characteristic 2 -/

private theorem two_zero {R : Type} [CommRing R] [CharP R 2] : (2 : R) = 0 :=
  CharTwo.two_eq_zero

private theorem four_zero {R : Type} [CommRing R] [CharP R 2] : (4 : R) = 0 := by
  have h : (4 : R) = 2 * 2 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem six_zero {R : Type} [CommRing R] [CharP R 2] : (6 : R) = 0 := by
  have h : (6 : R) = 2 * 3 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem eight_zero {R : Type} [CommRing R] [CharP R 2] : (8 : R) = 0 := by
  have h : (8 : R) = 2 * 4 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem ten_zero {R : Type} [CommRing R] [CharP R 2] : (10 : R) = 0 := by
  have h : (10 : R) = 2 * 5 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem twelve_zero {R : Type} [CommRing R] [CharP R 2] : (12 : R) = 0 := by
  have h : (12 : R) = 2 * 6 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem fourteen_zero {R : Type} [CommRing R] [CharP R 2] : (14 : R) = 0 := by
  have h : (14 : R) = 2 * 7 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

private theorem sixteen_zero {R : Type} [CommRing R] [CharP R 2] : (16 : R) = 0 := by
  have h : (16 : R) = 2 * 8 := by norm_num
  rw [h, CharTwo.two_eq_zero, zero_mul]

local macro "char2_ring" : tactic =>
  `(tactic| (
    apply CharTwo.add_eq_zero.mp
    ring_nf
    try simp only [two_zero, four_zero, six_zero, eight_zero, ten_zero, twelve_zero,
      fourteen_zero, sixteen_zero, mul_zero, zero_mul, add_zero, zero_add]))

local macro "char2_ring_sq" h:ident : tactic =>
  `(tactic| (
    apply CharTwo.add_eq_zero.mp
    ring_nf
    try simp only [two_zero, four_zero, six_zero, eight_zero, ten_zero, twelve_zero,
      fourteen_zero, sixteen_zero, mul_zero, zero_mul, add_zero, zero_add]
    try (
      simp only [$h:ident]
      ring_nf
      try simp only [two_zero, four_zero, six_zero, eight_zero, ten_zero, twelve_zero,
        fourteen_zero, sixteen_zero, mul_zero, zero_mul, add_zero, zero_add])))

/-! ## Section 1: Abstract isomorphism, stable abstract isomorphism, and `𝔸¹`-contractibility -/

section A1Contractibility

/-- Two coordinate rings of `G.Involutions` and `G.Cone` are isomorphic as abstract `K`-varieties. -/
def AbstractVarietyIso (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) : Prop :=
  Nonempty (G.Involutions ≃ₐ[K] G.Cone)

/-- `G.Involutions` and `G.Cone` become isomorphic as abstract `K`-varieties after multiplying
by some affine space `𝔸ʲ`. -/
def StableAbstractVarietyIso (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) : Prop :=
  ∃ j : ℕ, Nonempty (MvPolynomial (Fin j) G.Involutions ≃ₐ[K] MvPolynomial (Fin j) G.Cone)

/-- An affine `K`-scheme `Spec R` is `𝔸¹`-contractible if there is a `K`-algebra morphism
`c : R →ₐ[K] R[T]` restricting to the identity at `T = 1` and factoring through a `K`-rational
point `pt : R →ₐ[K] K` at `T = 0`. -/
def A1Contractible (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  ∃ (c : R →ₐ[K] Polynomial R) (pt : R →ₐ[K] K),
    ((Polynomial.aeval (1 : R)).restrictScalars K).comp c = AlgHom.id K R ∧
    ((Polynomial.aeval (0 : R)).restrictScalars K).comp c = (Algebra.ofId K R).comp pt

/-- Helper: lift a `K`-algebra hom `f : S →ₐ[K] R` to `Polynomial S →ₐ[K] Polynomial R`. -/
private def polyMapAlgHom {K S R : Type} [CommSemiring K] [CommSemiring S] [CommSemiring R]
    [Algebra K S] [Algebra K R] (f : S →ₐ[K] R) : Polynomial S →ₐ[K] Polynomial R where
  toRingHom := Polynomial.mapRingHom f.toRingHom
  commutes' a := by
    change Polynomial.map f.toRingHom (Polynomial.C (algebraMap K S a)) =
      Polynomial.C (algebraMap K R a)
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C (f.commutes a)

@[simp]
private theorem polyMapAlgHom_apply {K S R : Type} [CommSemiring K] [CommSemiring S]
    [CommSemiring R] [Algebra K S] [Algebra K R] (f : S →ₐ[K] R) (p : Polynomial S) :
    polyMapAlgHom f p = p.map f.toRingHom := rfl

/-- An abstract variety isomorphism is a stable abstract variety isomorphism (with `j = 0`). -/
theorem abstractVarietyIso_implies_stable {K A : Type} [Field K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) :
    AbstractVarietyIso K G → StableAbstractVarietyIso K G := by
  rintro ⟨e⟩
  refine ⟨0, ⟨?_⟩⟩
  let eI : MvPolynomial (Fin 0) G.Involutions ≃ₐ[K] G.Involutions :=
    (MvPolynomial.isEmptyAlgEquiv G.Involutions (Fin 0)).restrictScalars K
  let eC : MvPolynomial (Fin 0) G.Cone ≃ₐ[K] G.Cone :=
    (MvPolynomial.isEmptyAlgEquiv G.Cone (Fin 0)).restrictScalars K
  exact eI.trans (e.trans eC.symm)

/-- `𝔸¹`-contractibility passes to `K`-algebra retracts. -/
theorem a1Contractible_of_retract {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (i : R →ₐ[K] S) (r : S →ₐ[K] R)
    (hri : r.comp i = AlgHom.id K R) (hS : A1Contractible K S) : A1Contractible K R := by
  obtain ⟨cS, ptS, hc1, hc0⟩ := hS
  refine ⟨(polyMapAlgHom r).comp (cS.comp i), ptS.comp i, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    have h1 := AlgHom.congr_fun hc1 (i x)
    have hri_x := AlgHom.congr_fun hri x
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
      polyMapAlgHom_apply, AlgHom.id_apply, Polynomial.eval₂_map] at h1 ⊢
    have hidS : algebraMap S S = RingHom.id S := rfl
    have hidR : algebraMap R R = RingHom.id R := rfl
    have hhom := Polynomial.hom_eval₂ (cS (i x)) (algebraMap S S) r.toRingHom (1 : S)
    rw [h1, hidS, RingHom.comp_id, map_one] at hhom
    rw [hidR, RingHom.id_comp, ← hhom]
    exact hri_x
  · apply AlgHom.ext
    intro x
    have h0 := AlgHom.congr_fun hc0 (i x)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
      polyMapAlgHom_apply, Algebra.ofId_apply, Polynomial.eval₂_map] at h0 ⊢
    have hidS : algebraMap S S = RingHom.id S := rfl
    have hidR : algebraMap R R = RingHom.id R := rfl
    have hhom := Polynomial.hom_eval₂ (cS (i x)) (algebraMap S S) r.toRingHom (0 : S)
    rw [h0, hidS, RingHom.comp_id, map_zero] at hhom
    rw [hidR, RingHom.id_comp, ← hhom]
    exact r.commutes (ptS (i x))

/-- `𝔸¹`-contractibility transfers across `K`-algebra isomorphisms. -/
theorem a1Contractible_of_equiv {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (e : R ≃ₐ[K] S) (hS : A1Contractible K S) :
    A1Contractible K R :=
  a1Contractible_of_retract e.toAlgHom e.symm.toAlgHom (by ext x; simp) hS

/-- If `Spec S` is `𝔸¹`-contractible, then so is `Spec (S[X_i : i ∈ ι])` (in particular
`Spec (S[X₀, …, X_{j-1}]) = Spec S × 𝔸ʲ`). -/
theorem a1Contractible_of_mvPolynomial {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (ι : Type) (hS : A1Contractible K S) : A1Contractible K (MvPolynomial ι S) := by
  obtain ⟨cS, ptS, hc1, hc0⟩ := hS
  let cCoeff : S →+* Polynomial (MvPolynomial ι S) :=
    (Polynomial.mapRingHom (MvPolynomial.C : S →+* MvPolynomial ι S)).comp cS.toRingHom
  let cPoly : MvPolynomial ι S →ₐ[K] Polynomial (MvPolynomial ι S) :=
    { toRingHom := MvPolynomial.eval₂Hom cCoeff fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X
      commutes' := fun a => by
        change MvPolynomial.eval₂Hom cCoeff _ (MvPolynomial.C (algebraMap K S a)) =
          Polynomial.C (MvPolynomial.C (algebraMap K S a))
        rw [MvPolynomial.eval₂Hom_C]
        change (cS (algebraMap K S a)).map MvPolynomial.C = _
        rw [cS.commutes]
        change (Polynomial.C (algebraMap K S a)).map MvPolynomial.C = _
        rw [Polynomial.map_C] }
  let ptPoly : MvPolynomial ι S →ₐ[K] K :=
    { toRingHom := MvPolynomial.eval₂Hom ptS.toRingHom fun _ => (0 : K)
      commutes' := fun a => by
        change MvPolynomial.eval₂Hom ptS.toRingHom _ (MvPolynomial.C (algebraMap K S a)) = a
        rw [MvPolynomial.eval₂Hom_C]
        exact ptS.commutes a }
  refine ⟨cPoly, ptPoly, ?_, ?_⟩
  · apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro s
      have h1 := AlgHom.congr_fun hc1 s
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
        AlgHom.id_apply] at h1
      change Polynomial.eval₂ (RingHom.id _) 1 (cPoly (MvPolynomial.C s)) = MvPolynomial.C s
      have hcC : cPoly (MvPolynomial.C s) = (cS s).map (MvPolynomial.C : S →+* MvPolynomial ι S) := by
        change MvPolynomial.eval₂Hom cCoeff _ (MvPolynomial.C s) = _
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      rw [hcC, Polynomial.eval₂_map, RingHom.id_comp]
      have hidS : algebraMap S S = RingHom.id S := rfl
      have hhom := Polynomial.hom_eval₂ (cS s) (algebraMap S S)
        (MvPolynomial.C : S →+* MvPolynomial ι S) (1 : S)
      rw [h1, hidS, RingHom.comp_id, map_one] at hhom
      exact hhom.symm
    · intro i
      change Polynomial.eval₂ (RingHom.id _) 1 (cPoly (MvPolynomial.X i)) = MvPolynomial.X i
      have hcX : cPoly (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
        change MvPolynomial.eval₂Hom cCoeff _ (MvPolynomial.X i) = _
        rw [MvPolynomial.eval₂Hom_X']
      rw [hcX, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.id_apply, mul_one]
  · apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro s
      have h0 := AlgHom.congr_fun hc0 s
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
        Algebra.ofId_apply] at h0
      change Polynomial.eval₂ (RingHom.id _) 0 (cPoly (MvPolynomial.C s)) =
        MvPolynomial.C (algebraMap K S (ptPoly (MvPolynomial.C s)))
      have hcC : cPoly (MvPolynomial.C s) = (cS s).map (MvPolynomial.C : S →+* MvPolynomial ι S) := by
        change MvPolynomial.eval₂Hom cCoeff _ (MvPolynomial.C s) = _
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      have hptC : ptPoly (MvPolynomial.C s) = ptS s := by
        change MvPolynomial.eval₂Hom ptS.toRingHom _ (MvPolynomial.C s) = _
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      rw [hcC, hptC, Polynomial.eval₂_map, RingHom.id_comp]
      have hidS : algebraMap S S = RingHom.id S := rfl
      have hhom := Polynomial.hom_eval₂ (cS s) (algebraMap S S)
        (MvPolynomial.C : S →+* MvPolynomial ι S) (0 : S)
      rw [h0, hidS, RingHom.comp_id, map_zero] at hhom
      exact hhom.symm
    · intro i
      change Polynomial.eval₂ (RingHom.id _) 0 (cPoly (MvPolynomial.X i)) =
        algebraMap K (MvPolynomial ι S) (ptPoly (MvPolynomial.X i))
      have hcX : cPoly (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
        change MvPolynomial.eval₂Hom cCoeff _ (MvPolynomial.X i) = _
        rw [MvPolynomial.eval₂Hom_X']
      have hptX : ptPoly (MvPolynomial.X i) = 0 := by
        change MvPolynomial.eval₂Hom ptS.toRingHom _ (MvPolynomial.X i) = 0
        rw [MvPolynomial.eval₂Hom_X']
      rw [hcX, hptX, map_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_zero]

/-- Any nontrivial `ℕ`-graded `K`-algebra `S` with degree-`0` piece contained in `K` and
dilation morphism `dil : S →ₐ[K] S[T]` acting on degree `d` by `x ↦ C x * T ^ d` is
`𝔸¹`-contractible. -/
theorem a1Contractible_of_natGraded {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [Nontrivial S] (𝒜 : ℕ → Submodule K S) (hspan : ⨆ d, 𝒜 d = ⊤)
    (h0 : ∀ x ∈ 𝒜 0, ∃ c : K, x = algebraMap K S c)
    (dil : S →ₐ[K] Polynomial S)
    (hdil : ∀ (d : ℕ) (x : S), x ∈ 𝒜 d → dil x = Polynomial.C x * Polynomial.X ^ d) :
    A1Contractible K S := by
  let ev1 : S →ₐ[K] S := ((Polynomial.aeval (1 : S)).restrictScalars K).comp dil
  let ev0 : S →ₐ[K] S := ((Polynomial.aeval (0 : S)).restrictScalars K).comp dil
  have hev1 : ev1 = AlgHom.id K S := by
    have hle : (⨆ d, 𝒜 d) ≤ LinearMap.eqLocus ev1.toLinearMap LinearMap.id := by
      refine iSup_le fun d x hx => ?_
      change Polynomial.eval 1 (dil x) = x
      rw [hdil d x hx]
      simp
    rw [hspan] at hle
    apply AlgHom.ext
    intro x
    exact hle Submodule.mem_top
  have hev0_range : ∀ x : S, ∃ c : K, ev0 x = algebraMap K S c := by
    have hle : (⨆ d, 𝒜 d) ≤ Submodule.comap ev0.toLinearMap (Algebra.ofId K S).toLinearMap.range := by
      refine iSup_le fun d x hx => ?_
      change ev0 x ∈ (Algebra.ofId K S).toLinearMap.range
      cases d with
      | zero =>
        obtain ⟨c, rfl⟩ := h0 x hx
        refine ⟨c, ?_⟩
        change algebraMap K S c = Polynomial.eval 0 (dil (algebraMap K S c))
        rw [hdil 0 _ hx]
        simp
      | succ d =>
        refine ⟨0, ?_⟩
        change algebraMap K S 0 = Polynomial.eval 0 (dil x)
        rw [hdil (d + 1) x hx]
        simp
    rw [hspan] at hle
    intro x
    obtain ⟨c, hc⟩ := hle Submodule.mem_top (x := x)
    exact ⟨c, hc.symm⟩
  have hinj : Function.Injective (algebraMap K S) := RingHom.injective (algebraMap K S)
  choose ptFun hptFun using hev0_range
  let pt : S →ₐ[K] K :=
    { toFun := ptFun
      map_one' := hinj (by rw [← hptFun 1, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [← hptFun (x * y), map_mul, map_mul, hptFun x, hptFun y])
      map_zero' := hinj (by rw [← hptFun 0, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [← hptFun (x + y), map_add, map_add, hptFun x, hptFun y])
      commutes' := fun c => hinj (by rw [← hptFun (algebraMap K S c), ev0.commutes]; rfl) }
  refine ⟨dil, pt, hev1, ?_⟩
  ext x
  exact hptFun x

/-- On any polynomial ring `MvPolynomial ι K`, the dilation `X i ↦ C (f (X i)) * T`
scales every homogeneous polynomial of degree `d` by `T ^ d`. -/
private theorem dil_homogeneous {K ι R : Type} [CommSemiring K] [CommSemiring R] [Algebra K R]
    (f : MvPolynomial ι K →ₐ[K] R) {d : ℕ} {p : MvPolynomial ι K} (hp : p.IsHomogeneous d) :
    MvPolynomial.aeval (fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X) p =
      Polynomial.C (f p) * Polynomial.X ^ d := by
  classical
  let g : MvPolynomial ι K →ₐ[K] Polynomial R :=
    MvPolynomial.aeval fun i => Polynomial.C (f (MvPolynomial.X i)) * Polynomial.X
  change g p = Polynomial.C (f p) * Polynomial.X ^ d
  rw [p.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have hw := hp (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, Finsupp.prod, map_prod, map_prod,
    map_prod]
  have hprod : ∏ i ∈ s.support, g (MvPolynomial.X i ^ s i) =
      (∏ i ∈ s.support, Polynomial.C (f (MvPolynomial.X i ^ s i))) * Polynomial.X ^ d := by
    have hterm : ∀ i ∈ s.support, g (MvPolynomial.X i ^ s i) =
        Polynomial.C (f (MvPolynomial.X i ^ s i)) * Polynomial.X ^ s i := by
      intro i _
      rw [map_pow, map_pow, map_pow]
      dsimp only [g]
      rw [MvPolynomial.aeval_X, mul_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  have hgC : g (MvPolynomial.C (p.coeff s)) = Polynomial.C (f (MvPolynomial.C (p.coeff s))) := by
    rw [MvPolynomial.C_eq_algebraMap, g.commutes, f.commutes,
      IsScalarTower.algebraMap_apply K R (Polynomial R), ← Polynomial.C_eq_algebraMap]
  rw [hgC, mul_assoc]

/-- The reduced restricted nullcone `G.Cone` of EVERY finite-type affine group `G` over a
characteristic-2 field `K` is `𝔸¹`-contractible (by homogeneous dilation). -/
theorem cone_a1Contractible (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) : A1Contractible K G.Cone := by
  have hrsq0 : G.rsq 0 = 0 := Subtype.ext (zero_mul _)
  have hker0 : G.polyD.equations.radical ≤ RingHom.ker (G.model.atVector 0) :=
    (G.cone_equations 0).mpr hrsq0
  let pt0 : G.Cone →ₐ[K] K := Ideal.Quotient.liftₐ _ (G.model.atVector 0) fun _ hx => hker0 hx
  have : Nontrivial G.Cone := pt0.toRingHom.domain_nontrivial
  let dilQ : G.Q →ₐ[K] Polynomial G.Cone :=
    MvPolynomial.aeval fun i => Polynomial.C (G.polyD.restrict (MvPolynomial.X i)) * Polynomial.X
  have hdilQ_hom : ∀ (d : ℕ) (p : G.Q), p.IsHomogeneous d →
      dilQ p = Polynomial.C (G.polyD.restrict p) * Polynomial.X ^ d :=
    fun _ _ hp => dil_homogeneous G.polyD.restrict hp
  have hdilQ_ker : ∀ p ∈ G.polyD.equations.radical, dilQ p = 0 := by
    intro p hp
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [hdilQ_hom d _ (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
    have hcomp : MvPolynomial.homogeneousComponent d p ∈ G.polyD.equations.radical := by
      have hc := Differential.component_radical G.model.quadratic hp (d : ℤ)
      simpa only [Vertex.component_nat] using hc
    have hz : G.polyD.restrict (MvPolynomial.homogeneousComponent d p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hcomp
    rw [hz, map_zero, zero_mul]
  let dil : G.Cone →ₐ[K] Polynomial G.Cone :=
    Ideal.Quotient.liftₐ _ dilQ hdilQ_ker
  refine a1Contractible_of_natGraded G.coneDegree ?_ ?_ dil ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := G.polyD.restrict_surjective x
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d ?_
    exact ⟨MvPolynomial.homogeneousComponent d p, MvPolynomial.homogeneousComponent_mem d p, rfl⟩
  · rintro x ⟨p, hp, rfl⟩
    have hp0 : p = MvPolynomial.C (p.coeff 0) :=
      Vertex.Hom.constant (Vertex.hom_nat.mpr ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp))
    let c : K := p.coeff 0
    refine ⟨c, ?_⟩
    change G.polyD.restrict p = algebraMap K G.Cone c
    rw [hp0, MvPolynomial.C_eq_algebraMap, G.polyD.restrict.commutes]
  · rintro d x ⟨p, hp, rfl⟩
    change dilQ p = Polynomial.C (G.polyD.restrict p) * Polynomial.X ^ d
    exact hdilQ_hom d p ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)

/-- Criterion (6) of Theorem D (`thm:exponential`, `cohomology.tex` L2576–2578):
if `G.Involutions` and `G.Cone` are stably isomorphic as abstract `K`-varieties (`× 𝔸ʲ`),
then `G.Involutions` is `𝔸¹`-contractible. -/
theorem stableAbstractVarietyIso_implies_a1Contractible {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) :
    StableAbstractVarietyIso K G → A1Contractible K G.Involutions := by
  rintro ⟨j, ⟨e⟩⟩
  have hConePoly : A1Contractible K (MvPolynomial (Fin j) G.Cone) :=
    a1Contractible_of_mvPolynomial (Fin j) (cone_a1Contractible K G)
  have hInvPoly : A1Contractible K (MvPolynomial (Fin j) G.Involutions) :=
    a1Contractible_of_equiv e hConePoly
  let incl : G.Involutions →ₐ[K] MvPolynomial (Fin j) G.Involutions :=
    IsScalarTower.toAlgHom K G.Involutions (MvPolynomial (Fin j) G.Involutions)
  let retr : MvPolynomial (Fin j) G.Involutions →ₐ[K] G.Involutions :=
    (MvPolynomial.aeval (0 : Fin j → G.Involutions)).restrictScalars K
  refine a1Contractible_of_retract incl retr ?_ hInvPoly
  ext x
  simp [incl, retr]

/-- In particular, an abstract variety isomorphism `G.Involutions ≃ₐ[K] G.Cone` implies
`A1Contractible K G.Involutions`. -/
theorem abstractVarietyIso_implies_a1Contractible {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A)
    (h : AbstractVarietyIso K G) : A1Contractible K G.Involutions :=
  stableAbstractVarietyIso_implies_a1Contractible G (abstractVarietyIso_implies_stable G h)

end A1Contractibility

/-! ## Section 2: Unconditional stable non-isomorphism for `PGL₂` over every char-2 field `K` -/

section PGL2StableNonIso

attribute [local instance] PGL2.finite_type

/-- A non-principal invertible ideal of `R` extends along `MvPolynomial.C` to a non-principal
invertible ideal of `MvPolynomial ι R` for every index type `ι`. -/
theorem nonPrincipal_invertible_extends_to_mvPolynomial {R : Type} [CommRing R] (ι : Type)
    {I J : Ideal R} {c : R} (hc : c ≠ 0) (hIJ : I * J = Ideal.span {c})
    (hnp : ¬ I.IsPrincipal) :
    ∃ (I' J' : Ideal (MvPolynomial ι R)) (c' : MvPolynomial ι R),
      c' ≠ 0 ∧ I' * J' = Ideal.span {c'} ∧ ¬ I'.IsPrincipal := by
  let I' : Ideal (MvPolynomial ι R) := Ideal.map MvPolynomial.C I
  let J' : Ideal (MvPolynomial ι R) := Ideal.map MvPolynomial.C J
  refine ⟨I', J', MvPolynomial.C c, MvPolynomial.C_eq_zero.not.mpr hc, ?_, ?_⟩
  · rw [← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton]
  · rintro ⟨⟨f, hf⟩⟩
    have hmap := congrArg (Ideal.map (MvPolynomial.constantCoeff : MvPolynomial ι R →+* R)) hf
    rw [Ideal.map_map] at hmap
    have hcomp : (MvPolynomial.constantCoeff : MvPolynomial ι R →+* R).comp MvPolynomial.C =
        RingHom.id R := RingHom.ext fun r => by simp
    rw [hcomp, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hmap
    exact hnp ⟨⟨MvPolynomial.constantCoeff f, hmap⟩⟩

/-- If `R` has a non-principal invertible ideal, then `MvPolynomial ι R` cannot be ring-isomorphic
to any unique factorization domain `U`. -/
theorem mvPolynomial_not_ringEquiv_ufd {R U : Type} [CommRing R] [CommRing U] [IsDomain U]
    [UniqueFactorizationMonoid U] (ι : Type) {I J : Ideal R} {c : R} (hc : c ≠ 0)
    (hIJ : I * J = Ideal.span {c}) (hnp : ¬ I.IsPrincipal) :
    IsEmpty (MvPolynomial ι R ≃+* U) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨I', J', c', hc', hI'J', hnp'⟩ :=
    nonPrincipal_invertible_extends_to_mvPolynomial ι hc hIJ hnp
  let IU : Ideal U := Ideal.map e.toRingHom I'
  let JU : Ideal U := Ideal.map e.toRingHom J'
  have hIUJU : IU * JU = Ideal.span {e c'} := by
    rw [← Ideal.map_mul, hI'J', Ideal.map_span, Set.image_singleton]
    rfl
  have hec' : e c' ≠ 0 := by
    intro h0
    exact hc' (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨⟨g, hg⟩⟩ := PGL2.Cotner.ufd_invertible_principal hec' hIUJU
  have hback := congrArg (Ideal.map e.symm.toRingHom) hg
  rw [Ideal.map_map] at hback
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => e.symm_apply_apply x
  rw [hcomp, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hback
  exact hnp' ⟨⟨e.symm g, hback⟩⟩

private theorem projGen11_ne_zero (K : Type) [Field K] : PGL2.Cotner.projGen K 1 1 ≠ 0 := by
  intro h
  have hv : PGL2.Cotner.gen K 1 1 = 0 := congrArg Subtype.val h
  rw [PGL2.Cotner.gen] at hv
  have hX0 : PGL2.Cotner.ι K (X (1 : Fin 3) * X (1 : Fin 3)) = 0 := by
    have := congrArg (PGL2.Cotner.ι K (PGL2.Cotner.conic K) * ·) hv
    rw [mul_zero, ← mul_assoc, PGL2.Cotner.conic_mul_qInv, one_mul, ← map_mul] at this
    exact this
  exact mul_ne_zero (MvPolynomial.X_ne_zero 1) (MvPolynomial.X_ne_zero 1)
    (PGL2.Cotner.ι_injective K (hX0.trans (map_zero _).symm))

/-- Over every characteristic-2 field `K` and every `j : ℕ`, `MvPolynomial (Fin j) (PGL2.group K).Cone`
is `K`-algebra isomorphic to `MvPolynomial (Fin (j + 2)) K`. -/
def pgl2_cone_mvPolynomial_equiv (K : Type) [Field K] [CharP K 2] (j : ℕ) :
    MvPolynomial (Fin j) (PGL2.group K).Cone ≃ₐ[K] MvPolynomial (Fin (j + 2)) K := by
  let e1 : MvPolynomial (Fin j) (PGL2.group K).Cone ≃ₐ[K]
      MvPolynomial (Fin j) (MvPolynomial (Fin 2) K) :=
    MvPolynomial.mapAlgEquiv (Fin j) (PGL2.plane K)
  let e2 : MvPolynomial (Fin j) (MvPolynomial (Fin 2) K) ≃ₐ[K]
      MvPolynomial (Fin j ⊕ Fin 2) K :=
    (MvPolynomial.sumAlgEquiv K (Fin j) (Fin 2)).symm
  let e3 : MvPolynomial (Fin j ⊕ Fin 2) K ≃ₐ[K] MvPolynomial (Fin (j + 2)) K :=
    MvPolynomial.renameEquiv K finSumFinEquiv
  exact e1.trans (e2.trans e3)

/-- Unconditional stable non-isomorphism for `PGL₂` (even as abstract rings) over every
characteristic-2 field `K`: for every `j : ℕ`,
`I_{PGL₂} × 𝔸ʲ` and `N_{PGL₂} × 𝔸ʲ` have non-isomorphic coordinate rings. -/
theorem pgl2_not_stableRingIso (K : Type) [Field K] [CharP K 2] (j : ℕ) :
    IsEmpty (MvPolynomial (Fin j) (PGL2.group K).Involutions ≃+*
      MvPolynomial (Fin j) (PGL2.group K).Cone) := by
  refine ⟨fun e => ?_⟩
  let eInv : MvPolynomial (Fin j) (PGL2.Cotner.ProjComplement K) ≃+*
      MvPolynomial (Fin j) (PGL2.group K).Involutions :=
    MvPolynomial.mapEquiv (Fin j) (PGL2.Cotner.involutionProjEquiv K).symm.toRingEquiv
  let eCone : MvPolynomial (Fin j) (PGL2.group K).Cone ≃+* MvPolynomial (Fin (j + 2)) K :=
    (pgl2_cone_mvPolynomial_equiv K j).toRingEquiv
  exact (mvPolynomial_not_ringEquiv_ufd (U := MvPolynomial (Fin (j + 2)) K) (Fin j)
    (projGen11_ne_zero K) (PGL2.Cotner.lineIdeal_sq K)
    (PGL2.Cotner.lineIdeal_not_principal K)).false (eInv.trans (e.trans eCone))

/-- Unconditional stable non-isomorphism for `PGL₂` as `K`-varieties over every field `K` of
characteristic `2`. -/
theorem pgl2_not_stableAbstractVarietyIso (K : Type) [Field K] [CharP K 2] :
    ¬ StableAbstractVarietyIso K (PGL2.group K) := by
  rintro ⟨j, ⟨e⟩⟩
  exact (pgl2_not_stableRingIso K j).false e.toRingEquiv

end PGL2StableNonIso

/-! ## Section 3: Lemma `lem:chow` — the smooth threefold `D` and split octonions `K ⊕ Kj` -/

/-! ### Section 3A: Purely inseparable degree-4 algebra/field `K = F(√a, √b)` -/

section InsepQuarticAlgebra

/-- Anisotropy of the diagonal 2-fold Pfister quadratic form `x₀² + a x₁² + b x₂² + a b x₃²`
over a field `F`: this is the exact condition for `F[√a, √b]` to be a field of degree `4`. -/
def PurelyInsepQuadFormAniso {F : Type} [Field F] (a b : F) : Prop :=
  ∀ x : Fin 4 → F, x 0 ^ 2 + a * x 1 ^ 2 + b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0

/-- Explicit 4-dimensional commutative `R`-algebra `R[e₁, e₂]/(e₁² - a, e₂² - b)` with
basis `1, e₁, e₂, e₃ = e₁ e₂`. Works uniformly over any commutative ring `R` and any base change. -/
@[ext]
structure InsepQuartic (R : Type) (a b : R) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

namespace InsepQuartic

section CommRingStruct
variable {R : Type} [CommRing R] {a b : R}

instance : Zero (InsepQuartic R a b) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (InsepQuartic R a b) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (InsepQuartic R a b) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg (InsepQuartic R a b) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub (InsepQuartic R a b) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance : Mul (InsepQuartic R a b) :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 + a * x.c1 * y.c1 + b * x.c2 * y.c2 + a * b * x.c3 * y.c3,
     x.c0 * y.c1 + x.c1 * y.c0 + b * x.c2 * y.c3 + b * x.c3 * y.c2,
     x.c0 * y.c2 + x.c2 * y.c0 + a * x.c1 * y.c3 + a * x.c3 * y.c1,
     x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1⟩⟩
instance : SMul R (InsepQuartic R a b) :=
  ⟨fun r x => ⟨r * x.c0, r * x.c1, r * x.c2, r * x.c3⟩⟩

@[simp] theorem zero_c0 : (0 : InsepQuartic R a b).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : InsepQuartic R a b).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : InsepQuartic R a b).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : InsepQuartic R a b).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : InsepQuartic R a b).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : InsepQuartic R a b).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : InsepQuartic R a b).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : InsepQuartic R a b).c3 = 0 := rfl
@[simp] theorem add_c0 (x y : InsepQuartic R a b) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : InsepQuartic R a b) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : InsepQuartic R a b) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : InsepQuartic R a b) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c0 (x : InsepQuartic R a b) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : InsepQuartic R a b) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : InsepQuartic R a b) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : InsepQuartic R a b) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c0 (x y : InsepQuartic R a b) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : InsepQuartic R a b) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : InsepQuartic R a b) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : InsepQuartic R a b) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem smul_c0 (r : R) (x : InsepQuartic R a b) : (r • x).c0 = r * x.c0 := rfl
@[simp] theorem smul_c1 (r : R) (x : InsepQuartic R a b) : (r • x).c1 = r * x.c1 := rfl
@[simp] theorem smul_c2 (r : R) (x : InsepQuartic R a b) : (r • x).c2 = r * x.c2 := rfl
@[simp] theorem smul_c3 (r : R) (x : InsepQuartic R a b) : (r • x).c3 = r * x.c3 := rfl
@[simp] theorem mul_c0 (x y : InsepQuartic R a b) :
    (x * y).c0 = x.c0 * y.c0 + a * x.c1 * y.c1 + b * x.c2 * y.c2 + a * b * x.c3 * y.c3 := rfl
@[simp] theorem mul_c1 (x y : InsepQuartic R a b) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + b * x.c2 * y.c3 + b * x.c3 * y.c2 := rfl
@[simp] theorem mul_c2 (x y : InsepQuartic R a b) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + a * x.c1 * y.c3 + a * x.c3 * y.c1 := rfl
@[simp] theorem mul_c3 (x y : InsepQuartic R a b) :
    (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 := rfl

instance : CommRing (InsepQuartic R a b) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  right_distrib x y z := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring

instance : Module R (InsepQuartic R a b) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : Algebra R (InsepQuartic R a b) :=
  Algebra.ofModule
    (by intro r x y; ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring)
    (by intro r x y; ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring)

@[simp] theorem algebraMap_apply (r : R) :
    algebraMap R (InsepQuartic R a b) r = ⟨r, 0, 0, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext <;> simp

/-- The canonical coordinate equivalence `InsepQuartic R a b ≃ₗ[R] (Fin 4 → R)`. -/
def coordEquiv : InsepQuartic R a b ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- The quadratic norm / squaring form `x₀² + a x₁² + b x₂² + a b x₃²` on `InsepQuartic R a b`. -/
def sqMap (x : InsepQuartic R a b) : R :=
  x.c0 ^ 2 + a * x.c1 ^ 2 + b * x.c2 ^ 2 + a * b * x.c3 ^ 2

theorem sqMap_zero : sqMap (0 : InsepQuartic R a b) = 0 := by simp [sqMap]

theorem sqMap_add [CharP R 2] (x y : InsepQuartic R a b) :
    sqMap (x + y) = sqMap x + sqMap y := by
  dsimp only [sqMap, add_c0, add_c1, add_c2, add_c3]
  char2_ring

theorem sqMap_mul [CharP R 2] (x y : InsepQuartic R a b) :
    sqMap (x * y) = sqMap x * sqMap y := by
  dsimp only [sqMap, mul_c0, mul_c1, mul_c2, mul_c3]
  char2_ring

/-- In characteristic 2, every element of `InsepQuartic R a b` has square in the base ring `R`. -/
theorem sq_eq_algebraMap [CharP R 2] (x : InsepQuartic R a b) :
    x ^ 2 = algebraMap R (InsepQuartic R a b) (sqMap x) := by
  rw [pow_two, algebraMap_apply]
  ext
  · simp only [mul_c0, sqMap]; ring
  · simp only [mul_c1]; char2_ring
  · simp only [mul_c2]; char2_ring
  · simp only [mul_c3]; char2_ring

/-- The canonical coordinate-0 linear form `ℓ₀(x₀ + x₁ e₁ + x₂ e₂ + x₃ e₃) = x₀`. -/
def coord0Linear : InsepQuartic R a b →ₗ[R] R where
  toFun x := x.c0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord0Linear_apply (x : InsepQuartic R a b) :
    coord0Linear x = x.c0 := rfl

@[simp] theorem coord0Linear_one : coord0Linear (R := R) (a := a) (b := b) 1 = 1 := rfl

/-- Base-change ring homomorphism `InsepQuartic R a b →+* InsepQuartic S (f a) (f b)`. -/
def map {S : Type} [CommRing S] (f : R →+* S) :
    InsepQuartic R a b →+* InsepQuartic S (f a) (f b) where
  toFun x := ⟨f x.c0, f x.c1, f x.c2, f x.c3⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]

@[simp] theorem map_c0 {S : Type} [CommRing S] (f : R →+* S) (x : InsepQuartic R a b) :
    (map f x).c0 = f x.c0 := rfl
@[simp] theorem map_c1 {S : Type} [CommRing S] (f : R →+* S) (x : InsepQuartic R a b) :
    (map f x).c1 = f x.c1 := rfl
@[simp] theorem map_c2 {S : Type} [CommRing S] (f : R →+* S) (x : InsepQuartic R a b) :
    (map f x).c2 = f x.c2 := rfl
@[simp] theorem map_c3 {S : Type} [CommRing S] (f : R →+* S) (x : InsepQuartic R a b) :
    (map f x).c3 = f x.c3 := rfl

end CommRingStruct

section FieldStruct
variable {F : Type} [Field F] {a b : F}

theorem finrank_eq_four : Module.finrank F (InsepQuartic F a b) = 4 := by
  rw [(coordEquiv (R := F) (a := a) (b := b)).finrank_eq, Module.finrank_fin_fun]

theorem sqMap_ne_zero (h : PurelyInsepQuadFormAniso a b) {x : InsepQuartic F a b} (hx : x ≠ 0) :
    sqMap x ≠ 0 := by
  intro hz
  have hvec : ![x.c0, x.c1, x.c2, x.c3] = (0 : Fin 4 → F) := h ![x.c0, x.c1, x.c2, x.c3] hz
  apply hx
  ext
  · exact congrFun hvec 0
  · exact congrFun hvec 1
  · exact congrFun hvec 2
  · exact congrFun hvec 3

/-- Under `PurelyInsepQuadFormAniso a b`, `InsepQuartic F a b` is a field of degree 4 over `F`
with explicit inverse `x⁻¹ = (sqMap x)⁻¹ • x`. -/
@[instance_reducible]
def fieldOfAniso [CharP F 2] (h : PurelyInsepQuadFormAniso a b) : Field (InsepQuartic F a b) :=
  { (inferInstance : CommRing (InsepQuartic F a b)) with
    exists_pair_ne := ⟨0, 1, fun h01 => zero_ne_one (congrArg InsepQuartic.c0 h01)⟩
    inv := fun x => (sqMap x)⁻¹ • x
    inv_zero := by
      have : sqMap (0 : InsepQuartic F a b) = 0 := sqMap_zero
      change (sqMap (0 : InsepQuartic F a b))⁻¹ • (0 : InsepQuartic F a b) = 0
      rw [this, inv_zero, zero_smul]
    mul_inv_cancel := fun x hx => by
      have hsq : sqMap x ≠ 0 := sqMap_ne_zero h hx
      change x * ((sqMap x)⁻¹ • x) = 1
      rw [mul_smul_comm, ← pow_two, sq_eq_algebraMap, algebraMap_apply]
      ext <;> simp [inv_mul_cancel₀ hsq]
    nnqsmul := _
    qsmul := _ }

/-- Any pair of square roots `α² = a, β² = b` in an `F`-algebra `L` yields an `F`-algebra hom
`InsepQuartic F a b →ₐ[F] L`. -/
def evalRoots {L : Type} [CommRing L] [Algebra F L] {α β : L}
    (hα : α ^ 2 = algebraMap F L a) (hβ : β ^ 2 = algebraMap F L b) :
    InsepQuartic F a b →ₐ[F] L where
  toFun x :=
    algebraMap F L x.c0 + algebraMap F L x.c1 * α +
      algebraMap F L x.c2 * β + algebraMap F L x.c3 * (α * β)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [add_c0, add_c1, add_c2, add_c3, map_add]; ring
  map_mul' x y := by
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, map_add, map_mul]
    rw [← hα, ← hβ]
    ring
  commutes' r := by simp

end FieldStruct

end InsepQuartic

/-- Helper: in characteristic 2, the `(q + q)`-coefficient of `p ^ 2` is `(p.coeff q) ^ 2`. -/
private theorem coeff_sq_even {k σ : Type} [CommRing k] [CharP k 2]
    (p : MvPolynomial σ k) (q : σ →₀ ℕ) :
    (p ^ 2).coeff (q + q) = (p.coeff q) ^ 2 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    have hsq_p : (p₁ + p₂) ^ 2 = p₁ ^ 2 + p₂ ^ 2 := by char2_ring
    rw [hsq_p, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp₁, hp₂]
    char2_ring
  | monomial d r =>
    rw [pow_two, MvPolynomial.monomial_mul_monomial, ← pow_two, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    have hiff : d + d = q + q ↔ d = q := by
      constructor
      · intro h; ext i
        have hi := congrArg (fun f : σ →₀ ℕ => f i) h
        simp only [Finsupp.add_apply] at hi
        omega
      · rintro rfl; rfl
    by_cases h : d = q
    · subst h; simp
    · have hne : d + d ≠ q + q := fun h' => h (hiff.mp h')
      simp [h, hne]

/-- Helper: in characteristic 2, any monomial with an odd exponent has coefficient `0` in `p ^ 2`. -/
private theorem coeff_sq_of_odd {k σ : Type} [CommRing k] [CharP k 2]
    (p : MvPolynomial σ k) (m : σ →₀ ℕ) (i : σ) (hodd : ¬ Even (m i)) :
    (p ^ 2).coeff m = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    have hsq_p : (p₁ + p₂) ^ 2 = p₁ ^ 2 + p₂ ^ 2 := by char2_ring
    rw [hsq_p, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂, add_zero]
  | monomial d r =>
    rw [pow_two, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    have hne : d + d ≠ m := by
      intro h
      apply hodd
      rw [← h, Finsupp.add_apply]
      exact ⟨d i, rfl⟩
    simp [hne]

/-- Over EVERY field `k` of characteristic `2`, the function field
`F = FractionRing (MvPolynomial (Fin 2) k)` with `a = X₀, b = X₁` satisfies
`PurelyInsepQuadFormAniso a b`, hence `InsepQuartic F a b = F(√a, √b)` is a concrete
purely inseparable field extension of degree `4`. -/
theorem ratFunc2_purelyInsepQuadFormAniso (k : Type) [Field k] [CharP k 2] :
    PurelyInsepQuadFormAniso
      (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (X 0))
      (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) (X 1)) := by
  classical
  let R := MvPolynomial (Fin 2) k
  let F := FractionRing R
  intro x hx
  have hfrac : ∀ i : Fin 4, ∃ n d : R, d ≠ 0 ∧ algebraMap R F d * x i = algebraMap R F n := by
    intro i
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := R) (x i)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    refine ⟨n, d, hd0, ?_⟩
    rw [← hnd, mul_div_cancel₀ _ ((map_ne_zero_iff (algebraMap R F)
      (IsFractionRing.injective R F)).mpr hd0)]
  choose num den hden0 hden_eq using hfrac
  let D : R := den 0 * den 1 * den 2 * den 3
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hden0 0) (hden0 1)) (hden0 2)) (hden0 3)
  let p : Fin 4 → R := ![
    num 0 * den 1 * den 2 * den 3,
    den 0 * num 1 * den 2 * den 3,
    den 0 * den 1 * num 2 * den 3,
    den 0 * den 1 * den 2 * num 3
  ]
  have hp_eq : ∀ i : Fin 4, algebraMap R F (p i) = algebraMap R F D * x i := by
    intro i
    fin_cases i
    · dsimp [p, D]; simp only [map_mul]
      calc algebraMap R F (num 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3)
          = (algebraMap R F (den 0) * x 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3) := by rw [hden_eq 0]
        _ = algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3) * x 0 := by ring
    · dsimp [p, D]; simp only [map_mul]
      calc algebraMap R F (den 0) * algebraMap R F (num 1) * algebraMap R F (den 2) * algebraMap R F (den 3)
          = algebraMap R F (den 0) * (algebraMap R F (den 1) * x 1) * algebraMap R F (den 2) * algebraMap R F (den 3) := by rw [hden_eq 1]
        _ = algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3) * x 1 := by ring
    · dsimp [p, D]; simp only [map_mul]
      calc algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (num 2) * algebraMap R F (den 3)
          = algebraMap R F (den 0) * algebraMap R F (den 1) * (algebraMap R F (den 2) * x 2) * algebraMap R F (den 3) := by rw [hden_eq 2]
        _ = algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3) * x 2 := by ring
    · dsimp [p, D]; simp only [map_mul]
      calc algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (num 3)
          = algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * (algebraMap R F (den 3) * x 3) := by rw [hden_eq 3]
        _ = algebraMap R F (den 0) * algebraMap R F (den 1) * algebraMap R F (den 2) * algebraMap R F (den 3) * x 3 := by ring
  have hpoly : p 0 ^ 2 + X 0 * p 1 ^ 2 + X 1 * p 2 ^ 2 + X 0 * X 1 * p 3 ^ 2 = 0 := by
    apply IsFractionRing.injective R F
    simp only [map_add, map_mul, map_pow, map_zero, hp_eq]
    calc (algebraMap R F D * x 0) ^ 2 +
          algebraMap R F (X 0) * (algebraMap R F D * x 1) ^ 2 +
          algebraMap R F (X 1) * (algebraMap R F D * x 2) ^ 2 +
          algebraMap R F (X 0) * algebraMap R F (X 1) * (algebraMap R F D * x 3) ^ 2
        = (algebraMap R F D) ^ 2 *
            (x 0 ^ 2 + algebraMap R F (X 0) * x 1 ^ 2 + algebraMap R F (X 1) * x 2 ^ 2 +
              algebraMap R F (X 0) * algebraMap R F (X 1) * x 3 ^ 2) := by ring
      _ = (algebraMap R F D) ^ 2 * 0 := by rw [hx]
      _ = 0 := mul_zero _
  have hX_mul_coeff : ∀ (j : Fin 2) (f : R) (m : Fin 2 →₀ ℕ),
      (X j * f).coeff m = if 1 ≤ m j then f.coeff (m - Finsupp.single j 1) else 0 := by
    intro j f m
    change (MvPolynomial.monomial (Finsupp.single j 1) (1 : k) * f).coeff m = _
    rw [MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single j 1 ≤ m ↔ 1 ≤ m j := by
      constructor
      · intro h; simpa using h j
      · intro h i
        by_cases hij : i = j
        · subst hij; simpa using h
        · simp [Ne.symm hij]
    simp only [hle, one_mul]
  have hadd : ∀ (a b : R) (m : Fin 2 →₀ ℕ), (a + b).coeff m = a.coeff m + b.coeff m := by
    intro a b m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hp0_zero : p 0 = 0 := by
    ext q
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let m : Fin 2 →₀ ℕ := q + q
    have hm := congrArg (fun f : R => f.coeff m) hpoly
    rw [hadd, hadd, hadd] at hm
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    have h0 : (p 0 ^ 2).coeff m = ((p 0).coeff q) ^ 2 := coeff_sq_even (p 0) q
    have h1 : (X 0 * p 1 ^ 2).coeff m = 0 := by
      rw [hX_mul_coeff]
      split_ifs with hge
      · exact coeff_sq_of_odd (p 1) _ 0 (by
          rintro ⟨t, ht⟩
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at ht hge
          omega)
      · rfl
    have h2 : (X 1 * p 2 ^ 2).coeff m = 0 := by
      rw [hX_mul_coeff]
      split_ifs with hge
      · exact coeff_sq_of_odd (p 2) _ 1 (by
          rintro ⟨t, ht⟩
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at ht hge
          omega)
      · rfl
    have h3 : (X 0 * X 1 * p 3 ^ 2).coeff m = 0 := by
      rw [mul_assoc, hX_mul_coeff]
      split_ifs with hge
      · rw [hX_mul_coeff]
        split_ifs with hge1
        · exact coeff_sq_of_odd (p 3) _ 0 (by
            rintro ⟨t, ht⟩
            simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
              h10_ne, ↓reduceIte] at ht hge
            omega)
        · rfl
      · rfl
    rw [h0, h1, h2, h3, add_zero, add_zero, add_zero] at hm
    exact eq_zero_of_pow_eq_zero hm
  have hp1_zero : p 1 = 0 := by
    ext q
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let m : Fin 2 →₀ ℕ := q + q + Finsupp.single 0 1
    have hm := congrArg (fun f : R => f.coeff m) hpoly
    simp only [hp0_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    rw [hadd, hadd] at hm
    have h1 : (X 0 * p 1 ^ 2).coeff m = ((p 1).coeff q) ^ 2 := by
      rw [hX_mul_coeff]
      have hge0 : 1 ≤ m 0 := by simp [m]
      have hsub : m - Finsupp.single 0 1 = q + q := by
        ext i; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply]; omega
      simp only [hge0, ↓reduceIte, hsub]
      exact coeff_sq_even (p 1) q
    have h2 : (X 1 * p 2 ^ 2).coeff m = 0 := by
      rw [hX_mul_coeff]
      split_ifs with hge
      · exact coeff_sq_of_odd (p 2) _ 0 (by
          rintro ⟨t, ht⟩
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            h10_ne, ↓reduceIte] at ht
          omega)
      · rfl
    have h3 : (X 0 * X 1 * p 3 ^ 2).coeff m = 0 := by
      rw [mul_assoc, hX_mul_coeff]
      have hge0 : 1 ≤ m 0 := by simp [m]
      simp only [hge0, ↓reduceIte]
      rw [hX_mul_coeff]
      split_ifs with hge
      · exact coeff_sq_of_odd (p 3) _ 1 (by
          rintro ⟨t, ht⟩
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            h01_ne, ↓reduceIte] at ht hge
          omega)
      · rfl
    rw [h1, h2, h3, add_zero, add_zero] at hm
    exact eq_zero_of_pow_eq_zero hm
  have hp2_zero : p 2 = 0 := by
    ext q
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let m : Fin 2 →₀ ℕ := q + q + Finsupp.single 1 1
    have hm := congrArg (fun f : R => f.coeff m) hpoly
    simp only [hp0_zero, hp1_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    rw [hadd] at hm
    have h2 : (X 1 * p 2 ^ 2).coeff m = ((p 2).coeff q) ^ 2 := by
      rw [hX_mul_coeff]
      have hge1 : 1 ≤ m 1 := by simp [m]
      have hsub : m - Finsupp.single 1 1 = q + q := by
        ext i; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply]; omega
      simp only [hge1, ↓reduceIte, hsub]
      exact coeff_sq_even (p 2) q
    have h3 : (X 0 * X 1 * p 3 ^ 2).coeff m = 0 := by
      rw [mul_assoc, hX_mul_coeff]
      split_ifs with hge
      · rw [hX_mul_coeff]
        have hge1 : 1 ≤ (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) (1 : Fin 2) := by
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            h01_ne, ↓reduceIte]
          omega
        simp only [hge1, ↓reduceIte]
        exact coeff_sq_of_odd (p 3) _ 0 (by
          rintro ⟨t, ht⟩
          simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            h10_ne, ↓reduceIte] at ht hge
          omega)
      · rfl
    rw [h2, h3, add_zero] at hm
    exact eq_zero_of_pow_eq_zero hm
  have hp3_zero : p 3 = 0 := by
    rw [hp0_zero, hp1_zero, hp2_zero] at hpoly
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hpoly
    have hX01 : (X (0 : Fin 2) * X (1 : Fin 2) : R) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hpoly).resolve_left hX01)
  have hDF0 : algebraMap R F D ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hD0
  ext i
  have hpi : p i = 0 := by fin_cases i <;> assumption
  have hmul : algebraMap R F D * x i = 0 := by rw [← hp_eq i, hpi, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hDF0

end InsepQuarticAlgebra

/-! ### Section 3B: The smooth affine threefold `D = {s ∈ K : s² = ℓ(s)}` -/

section ChowThreefold

/-- The defining polynomial of `D = {s ∈ K : s² = ℓ(s)}` in 4 coordinates
`x₀² + a x₁² + b x₂² + a b x₃² + (c₀ x₀ + c₁ x₁ + c₂ x₂ + c₃ x₃)`. -/
def chowPoly {F : Type} [CommRing F] (a b c₀ c₁ c₂ c₃ : F) : MvPolynomial (Fin 4) F :=
  X 0 ^ 2 + C a * X 1 ^ 2 + C b * X 2 ^ 2 + C (a * b) * X 3 ^ 2 +
    (C c₀ * X 0 + C c₁ * X 1 + C c₂ * X 2 + C c₃ * X 3)

/-- The coordinate ring of the affine threefold `D = {s ∈ K : s² = ℓ(s)}` with `ℓ(1) = 1`. -/
abbrev ChowThreefoldCoord (F : Type) [CommRing F] (a b c₁ c₂ c₃ : F) :=
  MvPolynomial (Fin 4) F ⧸ Ideal.span {chowPoly a b 1 c₁ c₂ c₃}

/-- Bridge: vanishing of `chowPoly` on the coordinates of `s ∈ InsepQuartic F a b` is equivalent
to the equation `s² = ℓ(s) • 1` in characteristic 2. -/
theorem aeval_chowPoly_eq_zero_iff {F : Type} [CommRing F] [CharP F 2] {a b : F}
    (ℓ : InsepQuartic F a b →ₗ[F] F) (s : InsepQuartic F a b) :
    MvPolynomial.aeval (InsepQuartic.coordEquiv s)
      (chowPoly a b (ℓ ⟨1, 0, 0, 0⟩) (ℓ ⟨0, 1, 0, 0⟩) (ℓ ⟨0, 0, 1, 0⟩) (ℓ ⟨0, 0, 0, 1⟩)) = 0 ↔
      s ^ 2 = algebraMap F (InsepQuartic F a b) (ℓ s) := by
  have hℓs : ℓ s = s.c0 * ℓ ⟨1, 0, 0, 0⟩ + s.c1 * ℓ ⟨0, 1, 0, 0⟩ +
      s.c2 * ℓ ⟨0, 0, 1, 0⟩ + s.c3 * ℓ ⟨0, 0, 0, 1⟩ := by
    have hs : s = s.c0 • ⟨1, 0, 0, 0⟩ + s.c1 • ⟨0, 1, 0, 0⟩ +
        s.c2 • ⟨0, 0, 1, 0⟩ + s.c3 • ⟨0, 0, 0, 1⟩ := by
      ext <;> simp
    conv_lhs => rw [hs]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [InsepQuartic.sq_eq_algebraMap]
  have hev : MvPolynomial.aeval (InsepQuartic.coordEquiv s)
      (chowPoly a b (ℓ ⟨1, 0, 0, 0⟩) (ℓ ⟨0, 1, 0, 0⟩) (ℓ ⟨0, 0, 1, 0⟩) (ℓ ⟨0, 0, 0, 1⟩)) =
      InsepQuartic.sqMap s + ℓ s := by
    simp only [chowPoly, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      InsepQuartic.coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      InsepQuartic.sqMap, hℓs]
    change s.c0 ^ 2 + a * s.c1 ^ 2 + b * s.c2 ^ 2 + a * b * s.c3 ^ 2 +
      (ℓ ⟨1, 0, 0, 0⟩ * s.c0 + ℓ ⟨0, 1, 0, 0⟩ * s.c1 + ℓ ⟨0, 0, 1, 0⟩ * s.c2 +
        ℓ ⟨0, 0, 0, 1⟩ * s.c3) = _
    ring
  rw [hev]
  constructor
  · intro h0
    have hsq : InsepQuartic.sqMap s = ℓ s := CharTwo.add_eq_zero.mp h0
    rw [hsq]
  · intro h0
    have hsq : InsepQuartic.sqMap s = ℓ s := by
      have hc0 := congrArg InsepQuartic.c0 h0
      simpa using hc0
    rw [hsq, CharTwo.add_self_eq_zero]

/-- Smoothness of `D` everywhere: in characteristic 2, the partial derivative of
`chowPoly a b 1 c₁ c₂ c₃` with respect to `x₀` is identically `1`. -/
theorem chowPoly_pderiv_zero {F : Type} [CommRing F] [CharP F 2] (a b c₁ c₂ c₃ : F) :
    MvPolynomial.pderiv (0 : Fin 4) (chowPoly a b 1 c₁ c₂ c₃) = 1 := by
  simp only [chowPoly, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
    Derivation.map_one_eq_zero,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0),
    map_one, pow_two]
  char2_ring

/-- Explicit isomorphism `ChowThreefoldCoord L a b c₁ c₂ c₃ ≃ₐ[L] MvPolynomial (Fin 3) L`
over any characteristic-2 field `L` containing square roots `α² = a, β² = b` with `α + c₁ ≠ 0`. -/
def chowThreefold_iso_A3_of_roots {L : Type} [Field L] [CharP L 2]
    {a b c₁ c₂ c₃ α β : L} (hα : α ^ 2 = a) (hβ : β ^ 2 = b) (hne : α + c₁ ≠ 0) :
    ChowThreefoldCoord L a b c₁ c₂ c₃ ≃ₐ[L] MvPolynomial (Fin 3) L := by
  let u : L := (α + c₁)⁻¹
  have hu : (α + c₁) * u = 1 := mul_inv_cancel₀ hne
  let P₁ : MvPolynomial (Fin 3) L :=
    C u * (X 0 ^ 2 + X 0 + C (β + c₂) * X 1 + C (α * β + c₃) * X 2)
  let P₀ : MvPolynomial (Fin 3) L :=
    X 0 + C α * P₁ + C β * X 1 + C (α * β) * X 2
  let fwdQ : MvPolynomial (Fin 4) L →ₐ[L] MvPolynomial (Fin 3) L :=
    MvPolynomial.aeval ![P₀, P₁, X 1, X 2]
  have hlin : P₀ + C α * P₁ + C β * X 1 + C (α * β) * X 2 = X 0 := by
    dsimp only [P₀]; char2_ring
  have hquad : P₀ ^ 2 + C a * P₁ ^ 2 + C b * X 1 ^ 2 + C (a * b) * X 2 ^ 2 = X 0 ^ 2 := by
    have hCa : (C a : MvPolynomial (Fin 3) L) = C α ^ 2 := by rw [← map_pow, hα]
    have hCb : (C b : MvPolynomial (Fin 3) L) = C β ^ 2 := by rw [← map_pow, hβ]
    have hCab : (C (a * b) : MvPolynomial (Fin 3) L) = C (α * β) ^ 2 := by
      rw [← map_pow, mul_pow, hα, hβ]
    rw [hCa, hCb, hCab, ← hlin]
    char2_ring
  have hkill : fwdQ (chowPoly a b 1 c₁ c₂ c₃) = 0 := by
    have hev : fwdQ (chowPoly a b 1 c₁ c₂ c₃) =
        P₀ ^ 2 + C a * P₁ ^ 2 + C b * X 1 ^ 2 + C (a * b) * X 2 ^ 2 +
          (P₀ + C c₁ * P₁ + C c₂ * X 1 + C c₃ * X 2) := by
      simp only [chowPoly, fwdQ, map_add, map_mul, map_pow, map_one, one_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ← C_eq_algebraMap]
    rw [hev, hquad]
    have hCu : C (α + c₁) * P₁ = X 0 ^ 2 + X 0 + C (β + c₂) * X 1 + C (α * β + c₃) * X 2 := by
      dsimp only [P₁]
      rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
    have hmid : P₀ + C c₁ * P₁ + C c₂ * X 1 + C c₃ * X 2 =
        X 0 + C (α + c₁) * P₁ + C (β + c₂) * X 1 + C (α * β + c₃) * X 2 := by
      dsimp only [P₀]
      simp only [map_add]
      ring
    rw [hmid, hCu]
    char2_ring
  let I : Ideal (MvPolynomial (Fin 4) L) := Ideal.span {chowPoly a b 1 c₁ c₂ c₃}
  let mk : MvPolynomial (Fin 4) L →ₐ[L] ChowThreefoldCoord L a b c₁ c₂ c₃ :=
    Ideal.Quotient.mkₐ L I
  let fwd : ChowThreefoldCoord L a b c₁ c₂ c₃ →ₐ[L] MvPolynomial (Fin 3) L :=
    Ideal.Quotient.liftₐ I fwdQ fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, hkill, zero_mul]
  let bwd : MvPolynomial (Fin 3) L →ₐ[L] ChowThreefoldCoord L a b c₁ c₂ c₃ :=
    MvPolynomial.aeval ![mk (X 0 + C α * X 1 + C β * X 2 + C (α * β) * X 3), mk (X 2), mk (X 3)]
  haveI : Nontrivial (ChowThreefoldCoord L a b c₁ c₂ c₃) := fwd.toRingHom.domain_nontrivial
  haveI : CharP (ChowThreefoldCoord L a b c₁ c₂ c₃) 2 :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap L _)) 2
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MvPolynomial.aeval_X]
    fin_cases i
    · change fwdQ (X 0 + C α * X 1 + C β * X 2 + C (α * β) * X 3) = X 0
      have hval : fwdQ (X 0 + C α * X 1 + C β * X 2 + C (α * β) * X 3) =
          P₀ + C α * P₁ + C β * X 1 + C (α * β) * X 2 := by
        simp only [fwdQ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← C_eq_algebraMap]
      rw [hval]
      exact hlin
    · change fwdQ (X 2) = X 1
      simp [fwdQ]
    · change fwdQ (X 3) = X 2
      simp [fwdQ]
  · have hrel : mk (chowPoly a b 1 c₁ c₂ c₃) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let Y0 : ChowThreefoldCoord L a b c₁ c₂ c₃ :=
      mk (X 0 + C α * X 1 + C β * X 2 + C (α * β) * X 3)
    have hX1 : bwd P₁ = mk (X 1) := by
      have hbwd_P1 : bwd P₁ = algebraMap L _ u *
          (Y0 ^ 2 + Y0 + algebraMap L _ (β + c₂) * mk (X 2) +
            algebraMap L _ (α * β + c₃) * mk (X 3)) := by
        simp only [P₁, bwd, Y0, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hbwd_P1]
      have hαQ : algebraMap L (ChowThreefoldCoord L a b c₁ c₂ c₃) α ^ 2 = algebraMap L _ a := by
        rw [← map_pow, hα]
      have hβQ : algebraMap L (ChowThreefoldCoord L a b c₁ c₂ c₃) β ^ 2 = algebraMap L _ b := by
        rw [← map_pow, hβ]
      have hY0_val : Y0 = mk (X 0) + algebraMap L _ α * mk (X 1) + algebraMap L _ β * mk (X 2) +
          algebraMap L _ (α * β) * mk (X 3) := by
        dsimp only [Y0]
        simp only [map_add, map_mul, C_eq_algebraMap, mk.commutes]
      have hY0sq : Y0 ^ 2 =
          mk (X 0) ^ 2 + algebraMap L _ a * mk (X 1) ^ 2 + algebraMap L _ b * mk (X 2) ^ 2 +
            algebraMap L _ (a * b) * mk (X 3) ^ 2 := by
        rw [hY0_val, map_mul, map_mul, ← hαQ, ← hβQ]
        char2_ring
      have hrel' : mk (X 0) ^ 2 + algebraMap L _ a * mk (X 1) ^ 2 +
          algebraMap L _ b * mk (X 2) ^ 2 + algebraMap L _ (a * b) * mk (X 3) ^ 2 +
          (mk (X 0) + algebraMap L _ c₁ * mk (X 1) + algebraMap L _ c₂ * mk (X 2) +
            algebraMap L _ c₃ * mk (X 3)) = 0 := by
        simpa only [chowPoly, map_add, map_mul, map_pow, map_one, one_mul, C_eq_algebraMap,
          mk.commutes] using hrel
      have hsum_inner : Y0 ^ 2 + Y0 + algebraMap L _ (β + c₂) * mk (X 2) +
          algebraMap L _ (α * β + c₃) * mk (X 3) = algebraMap L _ (α + c₁) * mk (X 1) := by
        rw [hY0sq, hY0_val]
        simp only [map_add]
        have hsum0 : (mk (X 0) ^ 2 + algebraMap L _ a * mk (X 1) ^ 2 +
              algebraMap L _ b * mk (X 2) ^ 2 + algebraMap L _ (a * b) * mk (X 3) ^ 2) +
            (mk (X 0) + algebraMap L _ α * mk (X 1) + algebraMap L _ β * mk (X 2) +
              algebraMap L _ (α * β) * mk (X 3)) +
            (algebraMap L _ β + algebraMap L _ c₂) * mk (X 2) +
            (algebraMap L _ (α * β) + algebraMap L _ c₃) * mk (X 3) =
            (mk (X 0) ^ 2 + algebraMap L _ a * mk (X 1) ^ 2 +
              algebraMap L _ b * mk (X 2) ^ 2 + algebraMap L _ (a * b) * mk (X 3) ^ 2 +
              (mk (X 0) + algebraMap L _ c₁ * mk (X 1) + algebraMap L _ c₂ * mk (X 2) +
                algebraMap L _ c₃ * mk (X 3))) +
            (algebraMap L _ α + algebraMap L _ c₁) * mk (X 1) := by
          char2_ring
        rw [hsum0, hrel', zero_add]
      rw [hsum_inner, ← mul_assoc, ← map_mul, mul_comm u, hu, map_one, one_mul]
    have hX0 : bwd P₀ = mk (X 0) := by
      have hbwd_P0 : bwd P₀ = Y0 + algebraMap L _ α * bwd P₁ + algebraMap L _ β * mk (X 2) +
          algebraMap L _ (α * β) * mk (X 3) := by
        simp only [P₀, bwd, Y0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hbwd_P0, hX1]
      dsimp only [Y0]
      simp only [map_add, map_mul, C_eq_algebraMap, mk.commutes]
      char2_ring
    have hcomp : (bwd.comp fwd).comp mk = mk := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change bwd (fwdQ (X 0)) = mk (X 0)
        simpa [fwdQ] using hX0
      · change bwd (fwdQ (X 1)) = mk (X 1)
        simpa [fwdQ] using hX1
      · change bwd (fwdQ (X 2)) = mk (X 2)
        simp [fwdQ, bwd]
      · change bwd (fwdQ (X 3)) = mk (X 3)
        simp [fwdQ, bwd]
    apply AlgHom.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective L I q
    exact AlgHom.congr_fun hcomp p

/-- Helper: every element of an algebraically closed field has a square root. -/
private theorem exists_sqrt_of_isAlgClosed {L : Type} [Field L] [IsAlgClosed L] (c : L) :
    ∃ r : L, r ^ 2 = c := by
  let p : Polynomial L := Polynomial.X ^ 2 - Polynomial.C c
  have hp_deg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      have hlt : (Polynomial.C c).natDegree < (Polynomial.X ^ 2 : Polynomial L).natDegree := by
        simp
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
      simp
    rw [Polynomial.degree_eq_natDegree (by intro h; rw [h, Polynomial.natDegree_zero] at hnat; omega)]
    rw [hnat]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def] at hr
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hr
  exact hr

/-- Over the algebraic closure `AlgebraicClosure F`, `D` is isomorphic to affine 3-space `𝔸³`
whenever `a` is not a square in `F` (in particular whenever `PurelyInsepQuadFormAniso a b`). -/
def chowThreefold_geom_iso_A3 {F : Type} [Field F] [CharP F 2] {a b : F}
    (ha : ¬ IsSquare a) (c₁ c₂ c₃ : F) :
    ChowThreefoldCoord (AlgebraicClosure F)
      (algebraMap F (AlgebraicClosure F) a) (algebraMap F (AlgebraicClosure F) b)
      (algebraMap F (AlgebraicClosure F) c₁) (algebraMap F (AlgebraicClosure F) c₂)
      (algebraMap F (AlgebraicClosure F) c₃) ≃ₐ[AlgebraicClosure F]
    MvPolynomial (Fin 3) (AlgebraicClosure F) := by
  let L := AlgebraicClosure F
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
  let α : L := Classical.choose (exists_sqrt_of_isAlgClosed (algebraMap F L a))
  have hα : α ^ 2 = algebraMap F L a :=
    Classical.choose_spec (exists_sqrt_of_isAlgClosed (algebraMap F L a))
  let β : L := Classical.choose (exists_sqrt_of_isAlgClosed (algebraMap F L b))
  have hβ : β ^ 2 = algebraMap F L b :=
    Classical.choose_spec (exists_sqrt_of_isAlgClosed (algebraMap F L b))
  have hne : α + algebraMap F L c₁ ≠ 0 := by
    intro h0
    have hαc : α = algebraMap F L c₁ := CharTwo.add_eq_zero.mp h0
    apply ha
    refine ⟨c₁, ?_⟩
    apply (algebraMap F L).injective
    rw [map_mul, ← pow_two, ← hαc, hα]
  exact chowThreefold_iso_A3_of_roots hα hβ hne

/-- Helper: if `e ∈ M` satisfies `e² = algebraMap E M c` in characteristic 2, then
`E + E • e` is a subfield of `M` (as an `IntermediateField E M`) of degree `≤ 2` over `E`. -/
private def quadraticSubfield {E M : Type} [Field E] [CharP E 2] [Field M] [CharP M 2]
    [Algebra E M] {c : E} {e : M} (he : e ^ 2 = algebraMap E M c) :
    IntermediateField E M where
  carrier := {z : M | ∃ u v : E, z = algebraMap E M u + algebraMap E M v * e}
  add_mem' := by
    rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    simp only [map_add]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    refine ⟨u₁ * u₂ + c * v₁ * v₂, u₁ * v₂ + v₁ * u₂, ?_⟩
    simp only [map_add, map_mul, ← he]
    ring
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' u := ⟨u, 0, by simp⟩
  inv_mem' := by
    rintro z ⟨u, v, rfl⟩
    by_cases hz : algebraMap E M u + algebraMap E M v * e = 0
    · rw [hz, inv_zero]
      exact ⟨0, 0, by simp⟩
    · have hsq : (algebraMap E M u + algebraMap E M v * e) ^ 2 =
          algebraMap E M (u ^ 2 + c * v ^ 2) := by
        simp only [map_add, map_mul, map_pow, ← he]
        char2_ring
      have hd_ne : u ^ 2 + c * v ^ 2 ≠ 0 := by
        intro hd0
        rw [hd0, map_zero] at hsq
        exact hz (eq_zero_of_pow_eq_zero hsq)
      refine ⟨(u ^ 2 + c * v ^ 2)⁻¹ * u, (u ^ 2 + c * v ^ 2)⁻¹ * v, ?_⟩
      apply mul_left_cancel₀ hz
      rw [mul_inv_cancel₀ hz]
      simp only [map_mul]
      symm
      calc (algebraMap E M u + algebraMap E M v * e) *
            (algebraMap E M (u ^ 2 + c * v ^ 2)⁻¹ * algebraMap E M u +
              algebraMap E M (u ^ 2 + c * v ^ 2)⁻¹ * algebraMap E M v * e)
          = algebraMap E M (u ^ 2 + c * v ^ 2)⁻¹ *
              (algebraMap E M u + algebraMap E M v * e) ^ 2 := by ring
        _ = algebraMap E M (u ^ 2 + c * v ^ 2)⁻¹ * algebraMap E M (u ^ 2 + c * v ^ 2) := by
              rw [hsq]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]

/-- Parity obstruction at infinity (`lem:chow`, `cohomology.tex` L2482–2486):
if `PurelyInsepQuadFormAniso a b` holds over `F` (so `K = F(√a, √b)` is a field of degree 4),
then for EVERY finite field extension `E / F` admitting a nonzero point of `s² = 0` at infinity,
`Module.finrank F E` is EVEN! -/
theorem chowThreefold_infinity_no_odd_degree_point {F E : Type} [Field F] [CharP F 2]
    [Field E] [Algebra F E] [Module.Finite F E] {a b : F}
    (haniso : PurelyInsepQuadFormAniso a b)
    (x : Fin 4 → E) (hx_ne : x ≠ 0)
    (hx_eq : x 0 ^ 2 + algebraMap F E a * x 1 ^ 2 + algebraMap F E b * x 2 ^ 2 +
      algebraMap F E (a * b) * x 3 ^ 2 = 0) :
    Even (Module.finrank F E) := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  let L := AlgebraicClosure E
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap E L).injective 2
  obtain ⟨α, hα⟩ := exists_sqrt_of_isAlgClosed (algebraMap E L (algebraMap F E a))
  obtain ⟨β, hβ⟩ := exists_sqrt_of_isAlgClosed (algebraMap E L (algebraMap F E b))
  have hαF : α ^ 2 = algebraMap F L a := by
    rw [hα, ← IsScalarTower.algebraMap_apply F E L]
  have hβF : β ^ 2 = algebraMap F L b := by
    rw [hβ, ← IsScalarTower.algebraMap_apply F E L]
  have hlin0 : (algebraMap E L (x 0) + α * algebraMap E L (x 1)) +
      β * (algebraMap E L (x 2) + α * algebraMap E L (x 3)) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    have hsq : ((algebraMap E L (x 0) + α * algebraMap E L (x 1)) +
          β * (algebraMap E L (x 2) + α * algebraMap E L (x 3))) ^ 2 =
        algebraMap E L (x 0) ^ 2 + α ^ 2 * algebraMap E L (x 1) ^ 2 +
          β ^ 2 * algebraMap E L (x 2) ^ 2 + (α ^ 2 * β ^ 2) * algebraMap E L (x 3) ^ 2 := by
      char2_ring
    rw [hsq, hα, hβ]
    have hmap := congrArg (algebraMap E L) hx_eq
    simp only [map_add, map_mul, map_pow, map_zero] at hmap
    exact hmap
  by_cases hden : algebraMap E L (x 2) + α * algebraMap E L (x 3) = 0
  · -- Case 1: `α` already lies in `E`, giving a quadratic subfield `F(√a) ⊆ E`.
    have hnum : algebraMap E L (x 0) + α * algebraMap E L (x 1) = 0 := by
      rw [hden, mul_zero, add_zero] at hlin0
      exact hlin0
    have hex_e : ∃ e : E, algebraMap E L e = α := by
      by_cases hx3 : x 3 ≠ 0
      · refine ⟨x 2 / x 3, ?_⟩
        rw [map_div₀]
        have h3L : algebraMap E L (x 3) ≠ 0 :=
          (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hx3
        have hEq : algebraMap E L (x 2) = α * algebraMap E L (x 3) := CharTwo.add_eq_zero.mp hden
        rw [hEq, mul_div_cancel_right₀ _ h3L]
      · push Not at hx3
        have hx2 : x 2 = 0 := by
          rw [hx3, map_zero, mul_zero, add_zero] at hden
          exact (algebraMap E L).injective (hden.trans (map_zero _).symm)
        have hx1 : x 1 ≠ 0 := by
          intro hx1
          have hx0 : x 0 = 0 := by
            rw [hx1, map_zero, mul_zero, add_zero] at hnum
            exact (algebraMap E L).injective (hnum.trans (map_zero _).symm)
          apply hx_ne
          ext i; fin_cases i <;> assumption
        refine ⟨x 0 / x 1, ?_⟩
        rw [map_div₀]
        have h1L : algebraMap E L (x 1) ≠ 0 :=
          (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hx1
        have hEq : algebraMap E L (x 0) = α * algebraMap E L (x 1) := CharTwo.add_eq_zero.mp hnum
        rw [hEq, mul_div_cancel_right₀ _ h1L]
    obtain ⟨e, he⟩ := hex_e
    have he2 : e ^ 2 = algebraMap F E a := by
      apply (algebraMap E L).injective
      rw [map_pow, he, hα]
    let K1 : IntermediateField F E := quadraticSubfield he2
    let lin : (Fin 2 → F) →ₗ[F] K1 :=
      { toFun := fun v => ⟨algebraMap F E (v 0) + algebraMap F E (v 1) * e, ⟨v 0, v 1, rfl⟩⟩
        map_add' := fun v w => Subtype.ext (by
          change algebraMap F E (v 0 + w 0) + algebraMap F E (v 1 + w 1) * e =
            (algebraMap F E (v 0) + algebraMap F E (v 1) * e) +
            (algebraMap F E (w 0) + algebraMap F E (w 1) * e)
          simp only [map_add]; ring)
        map_smul' := fun r v => Subtype.ext (by
          simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, IntermediateField.coe_mul,
            RingHom.id_apply, map_mul]
          have hcoe : ((algebraMap F K1 r : K1) : E) = algebraMap F E r := rfl
          rw [hcoe]
          ring) }
    have hlin_bij : Function.Bijective lin := by
      refine ⟨?_, ?_⟩
      · intro v w hvw
        have hv : algebraMap F E (v 0) + algebraMap F E (v 1) * e =
            algebraMap F E (w 0) + algebraMap F E (w 1) * e := congrArg Subtype.val hvw
        have hval : algebraMap F E (v 0 + w 0) + algebraMap F E (v 1 + w 1) * e = 0 := by
          simp only [map_add]
          have hsum : algebraMap F E (v 0) + algebraMap F E (w 0) +
                (algebraMap F E (v 1) + algebraMap F E (w 1)) * e =
              (algebraMap F E (v 0) + algebraMap F E (v 1) * e) +
                (algebraMap F E (w 0) + algebraMap F E (w 1) * e) := by ring
          rw [hsum, hv, CharTwo.add_self_eq_zero]
        have hsq : (v 0 + w 0) ^ 2 + a * (v 1 + w 1) ^ 2 + b * 0 ^ 2 + a * b * 0 ^ 2 = 0 := by
          apply (algebraMap F E).injective
          simp only [map_add, map_mul, map_pow, map_zero, zero_pow (by decide : 2 ≠ 0),
            mul_zero, add_zero]
          have hsqE : (algebraMap F E (v 0) + algebraMap F E (w 0)) ^ 2 +
                algebraMap F E a * (algebraMap F E (v 1) + algebraMap F E (w 1)) ^ 2 =
              (algebraMap F E (v 0 + w 0) + algebraMap F E (v 1 + w 1) * e) ^ 2 := by
            rw [← he2, map_add, map_add]; char2_ring
          rw [hsqE, hval, zero_pow (by decide : 2 ≠ 0)]
        have hvec := haniso ![v 0 + w 0, v 1 + w 1, 0, 0] hsq
        ext i
        fin_cases i
        · exact CharTwo.add_eq_zero.mp (congrFun hvec 0)
        · exact CharTwo.add_eq_zero.mp (congrFun hvec 1)
      · rintro ⟨z, u, v, rfl⟩
        exact ⟨![u, v], Subtype.ext rfl⟩
    have hK1_dim : Module.finrank F K1 = 2 := by
      rw [← (LinearEquiv.ofBijective lin hlin_bij).finrank_eq, Module.finrank_fin_fun]
    have hmul := Module.finrank_mul_finrank F K1 E
    rw [hK1_dim] at hmul
    exact ⟨Module.finrank K1 E, by omega⟩
  · -- Case 2: `β = (x₀ + α x₁)/(x₂ + α x₃)` lies in `M = E + E α`, so `F(√a, √b) ↪ M`.
    let M : IntermediateField E L := quadraticSubfield hα
    let linM : (Fin 2 → E) →ₗ[E] M :=
      { toFun := fun v => ⟨algebraMap E L (v 0) + algebraMap E L (v 1) * α, ⟨v 0, v 1, rfl⟩⟩
        map_add' := fun v w => Subtype.ext (by
          change algebraMap E L (v 0 + w 0) + algebraMap E L (v 1 + w 1) * α =
            (algebraMap E L (v 0) + algebraMap E L (v 1) * α) +
            (algebraMap E L (w 0) + algebraMap E L (w 1) * α)
          simp only [map_add]; ring)
        map_smul' := fun r v => Subtype.ext (by
          simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, IntermediateField.coe_mul,
            RingHom.id_apply, map_mul]
          have hcoe : ((algebraMap E M r : M) : L) = algebraMap E L r := rfl
          rw [hcoe]
          ring) }
    have hlinM_surj : Function.Surjective linM := by
      rintro ⟨z, u, v, rfl⟩
      exact ⟨![u, v], Subtype.ext rfl⟩
    have : Module.Finite E M := Module.Finite.of_surjective linM hlinM_surj
    have : Module.Finite F M := Module.Finite.trans E M
    have hM_le : Module.finrank E M ≤ 2 := by
      have hle := LinearMap.finrank_le_finrank_of_surjective hlinM_surj
      simpa [Module.finrank_fin_fun] using hle
    have hM_pos : 0 < Module.finrank E M := Module.finrank_pos
    have hαM : α ∈ M := ⟨0, 1, by simp⟩
    have hnumM : algebraMap E L (x 0) + α * algebraMap E L (x 1) ∈ M :=
      ⟨x 0, x 1, by ring⟩
    have hdenM : algebraMap E L (x 2) + α * algebraMap E L (x 3) ∈ M :=
      ⟨x 2, x 3, by ring⟩
    have hβ_eq : β = (algebraMap E L (x 0) + α * algebraMap E L (x 1)) /
        (algebraMap E L (x 2) + α * algebraMap E L (x 3)) := by
      have hEq : β * (algebraMap E L (x 2) + α * algebraMap E L (x 3)) =
          algebraMap E L (x 0) + α * algebraMap E L (x 1) :=
        (CharTwo.add_eq_zero.mp hlin0).symm
      rw [← hEq, mul_div_cancel_right₀ _ hden]
    have hβM : β ∈ M := by
      rw [hβ_eq]
      exact M.div_mem hnumM hdenM
    let α' : M := ⟨α, hαM⟩
    let β' : M := ⟨β, hβM⟩
    have hα' : α' ^ 2 = algebraMap F M a := Subtype.ext hα
    have hβ' : β' ^ 2 = algebraMap F M b := Subtype.ext hβ
    let φ : InsepQuartic F a b →ₐ[F] M := InsepQuartic.evalRoots hα' hβ'
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      have hsub : φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
      by_contra hne
      have hsq_ne : InsepQuartic.sqMap (u - v) ≠ 0 :=
        InsepQuartic.sqMap_ne_zero haniso (sub_ne_zero.mpr hne)
      have h0 : algebraMap F M (InsepQuartic.sqMap (u - v)) = 0 := by
        rw [← φ.commutes, ← InsepQuartic.sq_eq_algebraMap, map_pow, hsub,
          zero_pow (by decide : 2 ≠ 0)]
      exact hsq_ne ((algebraMap F M).injective (h0.trans (map_zero _).symm))
    let K2 : IntermediateField F M :=
      { carrier := Set.range φ
        add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, map_add φ u v⟩
        zero_mem' := ⟨0, map_zero φ⟩
        mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, map_mul φ u v⟩
        one_mem' := ⟨1, map_one φ⟩
        algebraMap_mem' := fun r => ⟨algebraMap F _ r, φ.commutes r⟩
        inv_mem' := by
          rintro _ ⟨u, rfl⟩
          by_cases hu : u = 0
          · subst hu; rw [map_zero, inv_zero]; exact ⟨0, map_zero φ⟩
          · have hsq : InsepQuartic.sqMap u ≠ 0 := InsepQuartic.sqMap_ne_zero haniso hu
            refine ⟨(InsepQuartic.sqMap u)⁻¹ • u, ?_⟩
            have huM : φ u ≠ 0 := fun h0 => hu (hφ_inj (h0.trans (map_zero φ).symm))
            apply mul_left_cancel₀ huM
            rw [mul_inv_cancel₀ huM, ← map_mul]
            have h1 : u * ((InsepQuartic.sqMap u)⁻¹ • u) = 1 := by
              rw [mul_smul_comm, ← pow_two, InsepQuartic.sq_eq_algebraMap,
                InsepQuartic.algebraMap_apply]
              ext <;> simp [inv_mul_cancel₀ hsq]
            rw [h1, map_one] }
    let linK2 : InsepQuartic F a b →ₗ[F] K2 :=
      { toFun := fun u => ⟨φ u, ⟨u, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (map_add φ u v)
        map_smul' := fun r u => Subtype.ext (by
          change φ (r • u) = r • φ u
          exact map_smul φ r u) }
    let eK2 : InsepQuartic F a b ≃ₗ[F] K2 :=
      LinearEquiv.ofBijective linK2
        ⟨fun u v h => hφ_inj (congrArg Subtype.val h), fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
    have hK2_dim : Module.finrank F K2 = 4 := by
      rw [← eK2.finrank_eq, InsepQuartic.finrank_eq_four]
    have h1 := Module.finrank_mul_finrank F K2 M
    rw [hK2_dim] at h1
    have h2 := Module.finrank_mul_finrank F E M
    have heq : Module.finrank F E * Module.finrank E M = 4 * Module.finrank K2 M := h2.trans h1.symm
    have hcases : Module.finrank E M = 1 ∨ Module.finrank E M = 2 := by omega
    rcases hcases with h1' | h2'
    · rw [h1', mul_one] at heq
      exact ⟨2 * Module.finrank K2 M, by omega⟩
    · rw [h2'] at heq
      exact ⟨Module.finrank K2 M, by omega⟩

end ChowThreefold

/-! ### Section 3C: Split octonions `K ⊕ Kj`, involutory shears `g_s`, `G₂`-action, and transversality -/

section SplitOctonions

/-- The underlying module `K ⊕ K j` of the split octonions (`SplitOct K := K × K`),
where `(u, v)` represents `u + v j`. -/
abbrev SplitOct (K : Type) := K × K

section GeneralNormTrace
variable {F K : Type} [CommRing F] [CommRing K] [Algebra F K]

/-- Quadratic norm `N(u + v j) = u² + ℓ(u v)` on `K ⊕ K j`, given `sqMap : K → F` with
`x² = algebraMap F K (sqMap x)`. -/
def octNorm (sqMap : K → F) (ℓ : K →ₗ[F] F) (x : SplitOct K) : F :=
  sqMap x.1 + ℓ (x.1 * x.2)

/-- Trace `tr(u + v j) = ℓ(v)` on `K ⊕ K j`. -/
def octTrace (ℓ : K →ₗ[F] F) : SplitOct K →ₗ[F] F where
  toFun x := ℓ x.2
  map_add' x y := map_add ℓ x.2 y.2
  map_smul' r x := map_smul ℓ r x.2

/-- Polar bilinear form `B(x, y) = N(x + y) + N(x) + N(y)` in characteristic 2. -/
def octBilin (sqMap : K → F) (ℓ : K →ₗ[F] F) (x y : SplitOct K) : F :=
  octNorm sqMap ℓ (x + y) + octNorm sqMap ℓ x + octNorm sqMap ℓ y

/-- The shear substitution `g_s : u + v j ↦ (u + v s) + v j` (`cohomology.tex` L2492). -/
def octShear (s : K) : SplitOct K →ₗ[F] SplitOct K where
  toFun x := (x.1 + x.2 * s, x.2)
  map_add' x y := by
    ext
    · change (x.1 + y.1) + (x.2 + y.2) * s = (x.1 + x.2 * s) + (y.1 + y.2 * s); ring
    · rfl
  map_smul' r x := by
    ext
    · change r • x.1 + (r • x.2) * s = r • (x.1 + x.2 * s)
      rw [smul_mul_assoc, smul_add]
    · rfl

/-- `g_s` preserves the trace `tr(u + v j) = ℓ(v)`. -/
theorem octShear_trace (ℓ : K →ₗ[F] F) (s : K) (x : SplitOct K) :
    octTrace ℓ (octShear (F := F) s x) = octTrace ℓ x := rfl

/-- The subspace `K j = {(0, v) : v ∈ K}` is totally singular for `octNorm`. -/
theorem octNorm_zero_on_Kj {sqMap : K → F} (hsq0 : sqMap 0 = 0) (ℓ : K →ₗ[F] F) (v : K) :
    octNorm sqMap ℓ (0, v) = 0 := by
  simp [octNorm, hsq0]

variable [CharP F 2]

/-- In characteristic 2, `g_s` is involutory: `g_s (g_s x) = x`. -/
theorem octShear_involutive (s : K) (x : SplitOct K) :
    octShear (F := F) s (octShear (F := F) s x) = x := by
  have h2K : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap F K) 2, CharTwo.two_eq_zero, map_zero]
  ext
  · change (x.1 + x.2 * s) + x.2 * s = x.1
    calc (x.1 + x.2 * s) + x.2 * s = x.1 + 2 * (x.2 * s) := by ring
      _ = x.1 := by rw [h2K, zero_mul, add_zero]
  · rfl

/-- Explicit formula for the polar bilinear form: `B((u₁, v₁), (u₂, v₂)) = ℓ(u₁ v₂ + u₂ v₁)`. -/
theorem octBilin_eq {sqMap : K → F} (hsq_add : ∀ x y : K, sqMap (x + y) = sqMap x + sqMap y)
    (ℓ : K →ₗ[F] F) (x y : SplitOct K) :
    octBilin sqMap ℓ x y = ℓ (x.1 * y.2 + y.1 * x.2) := by
  unfold octBilin octNorm
  change sqMap (x.1 + y.1) + ℓ ((x.1 + y.1) * (x.2 + y.2)) +
      (sqMap x.1 + ℓ (x.1 * x.2)) + (sqMap y.1 + ℓ (y.1 * y.2)) = _
  rw [hsq_add]
  have hmul : (x.1 + y.1) * (x.2 + y.2) = x.1 * x.2 + (x.1 * y.2 + y.1 * x.2) + y.1 * y.2 := by
    ring
  rw [hmul, map_add, map_add]
  char2_ring

/-- Pairing with the identity element `(1, 0)` recovers the trace: `B((1, 0), x) = tr(x)`. -/
theorem octBilin_one_left {sqMap : K → F} (hsq_add : ∀ x y : K, sqMap (x + y) = sqMap x + sqMap y)
    (ℓ : K →ₗ[F] F) (x : SplitOct K) :
    octBilin sqMap ℓ (1, 0) x = octTrace ℓ x := by
  rw [octBilin_eq hsq_add]
  simp [octTrace]

/-- For every `s ∈ D` (i.e. `sqMap s = ℓ s`), `g_s` preserves the quadratic norm `octNorm`. -/
theorem octShear_norm {sqMap : K → F}
    (hsq_add : ∀ x y : K, sqMap (x + y) = sqMap x + sqMap y)
    (hsq_mul : ∀ x y : K, sqMap (x * y) = sqMap x * sqMap y)
    (hsq_eq : ∀ x : K, x ^ 2 = algebraMap F K (sqMap x))
    (ℓ : K →ₗ[F] F) {s : K} (hs : sqMap s = ℓ s) (x : SplitOct K) :
    octNorm sqMap ℓ (octShear (F := F) s x) = octNorm sqMap ℓ x := by
  unfold octNorm
  change sqMap (x.1 + x.2 * s) + ℓ ((x.1 + x.2 * s) * x.2) = sqMap x.1 + ℓ (x.1 * x.2)
  rw [hsq_add, hsq_mul]
  have hmul : (x.1 + x.2 * s) * x.2 = x.1 * x.2 + (x.2 ^ 2) * s := by ring
  rw [hmul, map_add, hsq_eq x.2, ← Algebra.smul_def, map_smul, smul_eq_mul, hs]
  char2_ring

/-- For every `s ∈ D`, `g_s` preserves the polar bilinear form `octBilin`. -/
theorem octShear_bilin {sqMap : K → F}
    (hsq_add : ∀ x y : K, sqMap (x + y) = sqMap x + sqMap y)
    (hsq_mul : ∀ x y : K, sqMap (x * y) = sqMap x * sqMap y)
    (hsq_eq : ∀ x : K, x ^ 2 = algebraMap F K (sqMap x))
    (ℓ : K →ₗ[F] F) {s : K} (hs : sqMap s = ℓ s) (x y : SplitOct K) :
    octBilin sqMap ℓ (octShear (F := F) s x) (octShear (F := F) s y) = octBilin sqMap ℓ x y := by
  unfold octBilin
  rw [← map_add (octShear (F := F) s), octShear_norm hsq_add hsq_mul hsq_eq ℓ hs,
    octShear_norm hsq_add hsq_mul hsq_eq ℓ hs, octShear_norm hsq_add hsq_mul hsq_eq ℓ hs]

end GeneralNormTrace

/-- Polar radical on the trace-zero space `V = ker tr` (`cohomology.tex` L2503):
when `K` is a field and `ℓ 1 = 1`, the polar radical of `octNorm|_V` is precisely the
unit line `F · (1, 0)`. -/
theorem octTraceZero_polar_radical {F K : Type} [Field F] [CharP F 2] [Field K] [Algebra F K]
    {sqMap : K → F} (hsq_add : ∀ x y : K, sqMap (x + y) = sqMap x + sqMap y)
    (ℓ : K →ₗ[F] F) (hℓ1 : ℓ 1 = 1) (x : SplitOct K) :
    (x ∈ LinearMap.ker (octTrace ℓ) ∧
      ∀ y ∈ LinearMap.ker (octTrace ℓ), octBilin sqMap ℓ x y = 0) ↔
    ∃ c : F, x = (algebraMap F K c, 0) := by
  constructor
  · rintro ⟨_, hrad⟩
    have hv : x.2 = 0 := by
      by_contra hv0
      have h0 := hrad (x.2⁻¹, 0) (by simp [octTrace])
      rw [octBilin_eq hsq_add] at h0
      simp only [mul_zero, zero_add, inv_mul_cancel₀ hv0, hℓ1] at h0
      exact one_ne_zero h0
    let c : F := ℓ x.1
    refine ⟨c, ?_⟩
    ext
    · change x.1 = algebraMap F K c
      by_contra hne
      let w : K := (x.1 - algebraMap F K c)⁻¹
      have hker : (0, w - algebraMap F K (ℓ w)) ∈ LinearMap.ker (octTrace ℓ) := by
        change ℓ (w - algebraMap F K (ℓ w)) = 0
        rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hℓ1, smul_eq_mul, mul_one, sub_self]
      have h0 := hrad (0, w - algebraMap F K (ℓ w)) hker
      rw [octBilin_eq hsq_add] at h0
      simp only [zero_mul, add_zero] at h0
      have hmul : x.1 * (w - algebraMap F K (ℓ w)) = x.1 * w - ℓ w • x.1 := by
        rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [hmul, map_sub, map_smul, smul_eq_mul] at h0
      have h1 : ℓ ((x.1 - algebraMap F K c) * w) = 0 := by
        rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sub, map_smul,
          smul_eq_mul, mul_comm c (ℓ w)]
        exact h0
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), hℓ1] at h1
      exact one_ne_zero h1
    · exact hv
  · rintro ⟨c, rfl⟩
    refine ⟨by simp [octTrace], ?_⟩
    intro y hy
    rw [octBilin_eq hsq_add]
    change ℓ (algebraMap F K c * y.2 + y.1 * 0) = 0
    rw [mul_zero, add_zero, ← Algebra.smul_def, map_smul, show ℓ y.2 = 0 from hy, smul_zero]

/-- Dimension counts for `K = InsepQuartic F a b`:
`dim_F V = 7` (trace-zero space) and `dim_F (ker ℓ) = 3` (the singular plane `V ∩ K j`),
so `ℙ(V ∩ K j) ≃ ℙ²` has codimension `3` in the 5-dimensional quadric `{N = 0} ⊂ ℙ(V)`. -/
theorem octTraceZero_finrank {F : Type} [Field F] {a b : F}
    (ℓ : InsepQuartic F a b →ₗ[F] F) (hℓ1 : ℓ 1 = 1) :
    Module.finrank F (LinearMap.ker (octTrace ℓ)) = 7 ∧
    Module.finrank F (LinearMap.ker ℓ) = 3 := by
  have : Module.Finite F (InsepQuartic F a b) :=
    Module.Finite.equiv (InsepQuartic.coordEquiv (R := F) (a := a) (b := b)).symm
  have hℓ_surj : Function.Surjective ℓ := fun r =>
    ⟨r • (1 : InsepQuartic F a b), by rw [map_smul, hℓ1, smul_eq_mul, mul_one]⟩
  have htr_surj : Function.Surjective (octTrace ℓ) := fun r =>
    ⟨(0, r • (1 : InsepQuartic F a b)), by change ℓ (r • 1) = r; rw [map_smul, hℓ1, smul_eq_mul, mul_one]⟩
  have hrk_ℓ := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self,
    InsepQuartic.finrank_eq_four] at hrk_ℓ
  have hrk_tr := LinearMap.finrank_range_add_finrank_ker (octTrace ℓ)
  rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self,
    Module.finrank_prod, InsepQuartic.finrank_eq_four] at hrk_tr
  exact ⟨by omega, by omega⟩

/-! #### Explicit Cayley–Dickson split-octonion multiplication `octMul` and `g_s ∈ G₂` -/

section CayleyDicksonOctonions

/-- The quadratic subalgebra `K₁ = R[e₁]/(e₁² - a)` inside `InsepQuartic R a b`. -/
@[ext]
private structure QuadAlg (R : Type) (a : R) where
  x0 : R
  x1 : R

namespace QuadAlg
variable {R : Type} [CommRing R] {a : R}

instance : Zero (QuadAlg R a) := ⟨⟨0, 0⟩⟩
instance : One (QuadAlg R a) := ⟨⟨1, 0⟩⟩
instance : Add (QuadAlg R a) := ⟨fun p q => ⟨p.x0 + q.x0, p.x1 + q.x1⟩⟩
instance : Neg (QuadAlg R a) := ⟨fun p => ⟨-p.x0, -p.x1⟩⟩
instance : Sub (QuadAlg R a) := ⟨fun p q => ⟨p.x0 - q.x0, p.x1 - q.x1⟩⟩
instance : Mul (QuadAlg R a) :=
  ⟨fun p q => ⟨p.x0 * q.x0 + a * p.x1 * q.x1, p.x0 * q.x1 + p.x1 * q.x0⟩⟩
instance : SMul R (QuadAlg R a) := ⟨fun r p => ⟨r * p.x0, r * p.x1⟩⟩

@[simp] theorem zero_x0 : (0 : QuadAlg R a).x0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : QuadAlg R a).x1 = 0 := rfl
@[simp] theorem one_x0 : (1 : QuadAlg R a).x0 = 1 := rfl
@[simp] theorem one_x1 : (1 : QuadAlg R a).x1 = 0 := rfl
@[simp] theorem add_x0 (p q : QuadAlg R a) : (p + q).x0 = p.x0 + q.x0 := rfl
@[simp] theorem add_x1 (p q : QuadAlg R a) : (p + q).x1 = p.x1 + q.x1 := rfl
@[simp] theorem neg_x0 (p : QuadAlg R a) : (-p).x0 = -p.x0 := rfl
@[simp] theorem neg_x1 (p : QuadAlg R a) : (-p).x1 = -p.x1 := rfl
@[simp] theorem sub_x0 (p q : QuadAlg R a) : (p - q).x0 = p.x0 - q.x0 := rfl
@[simp] theorem sub_x1 (p q : QuadAlg R a) : (p - q).x1 = p.x1 - q.x1 := rfl
@[simp] theorem smul_x0 (r : R) (p : QuadAlg R a) : (r • p).x0 = r * p.x0 := rfl
@[simp] theorem smul_x1 (r : R) (p : QuadAlg R a) : (r • p).x1 = r * p.x1 := rfl
@[simp] theorem mul_x0 (p q : QuadAlg R a) : (p * q).x0 = p.x0 * q.x0 + a * p.x1 * q.x1 := rfl
@[simp] theorem mul_x1 (p q : QuadAlg R a) : (p * q).x1 = p.x0 * q.x1 + p.x1 * q.x0 := rfl

instance : CommRing (QuadAlg R a) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp only [mul_x0, mul_x1] <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp only [mul_x0, mul_x1, add_x0, add_x1] <;> ring
  right_distrib x y z := by ext <;> simp only [mul_x0, mul_x1, add_x0, add_x1] <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp only [mul_x0, mul_x1] <;> ring

private def sq1 (p : QuadAlg R a) : R := p.x0 ^ 2 + a * p.x1 ^ 2
private def emb (r : R) : QuadAlg R a := ⟨r, 0⟩

end QuadAlg

/-- The split quaternion algebra `Q = K₁ ⊕ K₁ j` (`j² = j`, `j e₁ = e₁ + e₁ j`). -/
@[ext]
private structure SplitQuat (R : Type) (a : R) where
  pa : QuadAlg R a
  pb : QuadAlg R a

namespace SplitQuat
variable {R : Type} [CommRing R] {a : R}

private def zero : SplitQuat R a := ⟨0, 0⟩
private def one : SplitQuat R a := ⟨1, 0⟩
private def add (p q : SplitQuat R a) : SplitQuat R a := ⟨p.pa + q.pa, p.pb + q.pb⟩
private def smul (r : R) (p : SplitQuat R a) : SplitQuat R a := ⟨r • p.pa, r • p.pb⟩
private def mul (p q : SplitQuat R a) : SplitQuat R a :=
  ⟨p.pa * q.pa + p.pb * (q.pa + QuadAlg.emb q.pa.x0),
   p.pa * q.pb + p.pb * q.pa + p.pb * QuadAlg.emb q.pb.x0⟩
private def conj (p : SplitQuat R a) : SplitQuat R a := ⟨p.pa + QuadAlg.emb p.pb.x0, p.pb⟩
private def norm (p : SplitQuat R a) : R := QuadAlg.sq1 p.pa + (p.pa * p.pb).x0
private def trace (p : SplitQuat R a) : R := p.pb.x0

private theorem mul_assoc [CharP R 2] (p q r : SplitQuat R a) :
    mul (mul p q) r = mul p (mul q r) := by
  ext <;> dsimp only [mul, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1] <;> char2_ring

private theorem one_mul (p : SplitQuat R a) : mul one p = p := by
  ext <;> simp [mul, one, QuadAlg.emb]

private theorem mul_one [CharP R 2] (p : SplitQuat R a) : mul p one = p := by
  ext <;> dsimp only [mul, one, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1, QuadAlg.one_x0, QuadAlg.one_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;> char2_ring

private theorem zero_mul (p : SplitQuat R a) : mul zero p = zero := by
  ext <;> simp [mul, zero, QuadAlg.emb]

private theorem mul_zero (p : SplitQuat R a) : mul p zero = zero := by
  ext <;> simp [mul, zero, QuadAlg.emb]

private theorem conj_zero : conj (zero (R := R) (a := a)) = zero := by
  ext <;> simp [conj, zero, QuadAlg.emb]

private theorem conj_one : conj (one (R := R) (a := a)) = one := by
  ext <;> simp [conj, one, QuadAlg.emb]

private theorem conj_conj [CharP R 2] (p : SplitQuat R a) : conj (conj p) = p := by
  ext <;> dsimp only [conj, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1] <;> char2_ring

private theorem conj_add (p q : SplitQuat R a) : conj (add p q) = add (conj p) (conj q) := by
  ext <;> simp [conj, add, QuadAlg.emb]; ring

private theorem conj_smul (r : R) (p : SplitQuat R a) : conj (smul r p) = smul r (conj p) := by
  ext <;> simp [conj, smul, QuadAlg.emb]; ring

private theorem conj_mul [CharP R 2] (p q : SplitQuat R a) :
    conj (mul p q) = mul (conj q) (conj p) := by
  ext <;> dsimp only [conj, mul, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1] <;> char2_ring

private theorem conj_mul_self [CharP R 2] (p : SplitQuat R a) :
    mul (conj p) p = smul (norm p) one := by
  ext <;> dsimp only [mul, conj, smul, norm, one, QuadAlg.emb, QuadAlg.sq1,
    QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.smul_x0,
    QuadAlg.smul_x1, QuadAlg.one_x0, QuadAlg.one_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
    char2_ring

private theorem norm_conj [CharP R 2] (p : SplitQuat R a) : norm (conj p) = norm p := by
  dsimp only [norm, conj, QuadAlg.sq1, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.add_x0,
    QuadAlg.add_x1]
  char2_ring

private theorem mul_conj_self [CharP R 2] (p : SplitQuat R a) :
    mul p (conj p) = smul (norm p) one := by
  have h := conj_mul_self (conj p)
  rw [conj_conj, norm_conj] at h
  exact h

private theorem norm_mul [CharP R 2] (p q : SplitQuat R a) :
    norm (mul p q) = norm p * norm q := by
  have h : smul (norm (mul p q)) (one (R := R) (a := a)) =
      smul (norm p * norm q) one := by
    calc smul (norm (mul p q)) one
        = mul (conj (mul p q)) (mul p q) := (conj_mul_self _).symm
      _ = mul (mul (conj q) (conj p)) (mul p q) := by rw [conj_mul]
      _ = mul (conj q) (mul (mul (conj p) p) q) := by rw [mul_assoc, mul_assoc]
      _ = mul (conj q) (mul (smul (norm p) one) q) := by rw [conj_mul_self]
      _ = smul (norm p) (mul (conj q) q) := by
          ext <;> dsimp only [mul, smul, one, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1,
            QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.smul_x0, QuadAlg.smul_x1,
            QuadAlg.one_x0, QuadAlg.one_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;> ring
      _ = smul (norm p) (smul (norm q) one) := by rw [conj_mul_self]
      _ = smul (norm p * norm q) one := by ext <;> simp [smul, one]
  have hc0 := congrArg (fun x : SplitQuat R a => x.pa.x0) h
  simpa [smul, one] using hc0

private theorem norm_add [CharP R 2] (p q : SplitQuat R a) :
    norm (add p q) = norm p + norm q + trace (mul (conj p) q) := by
  dsimp only [norm, add, trace, mul, conj, QuadAlg.sq1, QuadAlg.emb, QuadAlg.mul_x0,
    QuadAlg.mul_x1, QuadAlg.add_x0, QuadAlg.add_x1]
  char2_ring

private theorem norm_smul (r : R) (p : SplitQuat R a) : norm (smul r p) = r ^ 2 * norm p := by
  dsimp only [norm, smul, QuadAlg.sq1, QuadAlg.mul_x0, QuadAlg.smul_x0, QuadAlg.smul_x1]
  ring

private theorem trace_smul (r : R) (p : SplitQuat R a) : trace (smul r p) = r * trace p := rfl

private theorem trace_mul_comm (p q : SplitQuat R a) : trace (mul p q) = trace (mul q p) := by
  dsimp only [trace, mul, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.add_x0]
  ring

private theorem add_conj [CharP R 2] (p : SplitQuat R a) :
    add p (conj p) = smul (trace p) one := by
  ext <;> dsimp only [add, conj, smul, trace, one, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1,
    QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.one_x0, QuadAlg.one_x1, QuadAlg.zero_x0,
    QuadAlg.zero_x1] <;> char2_ring

private theorem mul_add_left (p q r : SplitQuat R a) :
    mul p (add q r) = add (mul p q) (mul p r) := by
  ext <;> dsimp only [mul, add, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1] <;> ring

private theorem mul_add_right (p q r : SplitQuat R a) :
    mul (add p q) r = add (mul p r) (mul q r) := by
  ext <;> dsimp only [mul, add, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1] <;> ring

private theorem mul_smul_left (r : R) (p q : SplitQuat R a) :
    mul (smul r p) q = smul r (mul p q) := by
  ext <;> dsimp only [mul, smul, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1, QuadAlg.smul_x0, QuadAlg.smul_x1] <;> ring

private theorem mul_smul_right (r : R) (p q : SplitQuat R a) :
    mul p (smul r q) = smul r (mul p q) := by
  ext <;> dsimp only [mul, smul, QuadAlg.emb, QuadAlg.mul_x0, QuadAlg.mul_x1, QuadAlg.add_x0,
    QuadAlg.add_x1, QuadAlg.smul_x0, QuadAlg.smul_x1] <;> ring

private theorem add_assoc (p q r : SplitQuat R a) : add (add p q) r = add p (add q r) := by
  ext <;> simp [add, _root_.add_assoc]

private theorem add_comm (p q : SplitQuat R a) : add p q = add q p := by
  ext <;> simp [add, _root_.add_comm]

private theorem add_self [CharP R 2] (p : SplitQuat R a) : add p p = zero := by
  ext <;> exact CharTwo.add_self_eq_zero _

private theorem add_zero (p : SplitQuat R a) : add p zero = p := by ext <;> simp [add, zero]
private theorem zero_add (p : SplitQuat R a) : add zero p = p := by ext <;> simp [add, zero]
private theorem smul_add (r : R) (p q : SplitQuat R a) : smul r (add p q) = add (smul r p) (smul r q) := by
  ext <;> simp [smul, add, mul_add]
private theorem add_smul (r s : R) (p : SplitQuat R a) : smul (r + s) p = add (smul r p) (smul s p) := by
  ext <;> simp [smul, add, _root_.add_mul]
private theorem smul_smul (r s : R) (p : SplitQuat R a) : smul r (smul s p) = smul (r * s) p := by
  ext <;> simp [smul, _root_.mul_assoc]

end SplitQuat

variable {R : Type} [CommRing R] {a b : R}

/-- Conversion from `SplitOct (InsepQuartic R a b) = K ⊕ K j` to the Cayley–Dickson
representation `Q × Q` (`O = Q ⊕ Q e₂`). -/
private def toCD (x : SplitOct (InsepQuartic R a b)) : SplitQuat R a × SplitQuat R a :=
  (⟨⟨x.1.c0, x.1.c1⟩, ⟨x.2.c0, x.2.c1⟩⟩,
   ⟨⟨x.1.c2 + x.2.c2, x.1.c3 + x.2.c3⟩, ⟨x.2.c2, x.2.c3⟩⟩)

/-- Inverse conversion `Q × Q → SplitOct (InsepQuartic R a b)`. -/
private def ofCD (z : SplitQuat R a × SplitQuat R a) : SplitOct (InsepQuartic R a b) :=
  (⟨z.1.pa.x0, z.1.pa.x1, z.2.pa.x0 + z.2.pb.x0, z.2.pa.x1 + z.2.pb.x1⟩,
   ⟨z.1.pb.x0, z.1.pb.x1, z.2.pb.x0, z.2.pb.x1⟩)

private theorem toCD_add (x y : SplitOct (InsepQuartic R a b)) :
    toCD (x + y) = (SplitQuat.add (toCD x).1 (toCD y).1, SplitQuat.add (toCD x).2 (toCD y).2) := by
  apply Prod.ext <;> ext <;> dsimp only [toCD, SplitQuat.add, Prod.fst_add, Prod.snd_add,
    InsepQuartic.add_c0, InsepQuartic.add_c1, InsepQuartic.add_c2, InsepQuartic.add_c3,
    QuadAlg.add_x0, QuadAlg.add_x1] <;> ring

private theorem toCD_smul (r : R) (x : SplitOct (InsepQuartic R a b)) :
    toCD (r • x) = (SplitQuat.smul r (toCD x).1, SplitQuat.smul r (toCD x).2) := by
  apply Prod.ext <;> ext <;> dsimp only [toCD, SplitQuat.smul, Prod.smul_fst, Prod.smul_snd,
    InsepQuartic.smul_c0, InsepQuartic.smul_c1, InsepQuartic.smul_c2, InsepQuartic.smul_c3,
    QuadAlg.smul_x0, QuadAlg.smul_x1] <;> ring

/-- Cayley–Dickson multiplication on `Q × Q`:
`(p, q) * (r, w) = (p r + b bar(w) q, w p + q bar(r))`. -/
private def cdMul (x y : SplitQuat R a × SplitQuat R a) : SplitQuat R a × SplitQuat R a :=
  (SplitQuat.add (SplitQuat.mul x.1 y.1) (SplitQuat.smul b (SplitQuat.mul (SplitQuat.conj y.2) x.2)),
   SplitQuat.add (SplitQuat.mul y.2 x.1) (SplitQuat.mul x.2 (SplitQuat.conj y.1)))

/-- Explicit split-octonion multiplication on `SplitOct (InsepQuartic R a b) = K ⊕ K j`,
transported from the Cayley–Dickson doubling `Q ⊕ Q e₂`. -/
def octMul (x y : SplitOct (InsepQuartic R a b)) : SplitOct (InsepQuartic R a b) :=
  ofCD (cdMul (b := b) (toCD x) (toCD y))

/-- The shear `g_s` in Cayley–Dickson coordinates `Q × Q`. -/
private def cdShear (s : InsepQuartic R a b) (z : SplitQuat R a × SplitQuat R a) :
    SplitQuat R a × SplitQuat R a :=
  let s1 : QuadAlg R a := ⟨s.c0, s.c1⟩
  let s2 : QuadAlg R a := ⟨s.c2, s.c3⟩
  (⟨z.1.pa + z.1.pb * s1 + b • (z.2.pb * s2), z.1.pb⟩,
   ⟨z.2.pa + z.1.pb * s2 + z.2.pb * s1, z.2.pb⟩)

private theorem toCD_octShear (s : InsepQuartic R a b) (x : SplitOct (InsepQuartic R a b)) :
    toCD (octShear (F := R) s x) = cdShear s (toCD x) := by
  apply Prod.ext <;> ext <;>
    dsimp only [toCD, octShear, LinearMap.coe_mk, AddHom.coe_mk, cdShear,
      InsepQuartic.add_c0, InsepQuartic.add_c1, InsepQuartic.add_c2, InsepQuartic.add_c3,
      InsepQuartic.mul_c0, InsepQuartic.mul_c1, InsepQuartic.mul_c2, InsepQuartic.mul_c3,
      QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0, QuadAlg.mul_x1,
      QuadAlg.smul_x0, QuadAlg.smul_x1] <;> ring

private def cdAdd (x y : SplitQuat R a × SplitQuat R a) : SplitQuat R a × SplitQuat R a :=
  (SplitQuat.add x.1 y.1, SplitQuat.add x.2 y.2)

private theorem cdMul_add_left (x y z : SplitQuat R a × SplitQuat R a) :
    cdMul (b := b) x (cdAdd y z) = cdAdd (cdMul (b := b) x y) (cdMul (b := b) x z) := by
  apply Prod.ext
  · dsimp only [cdMul, cdAdd]
    rw [SplitQuat.mul_add_left, SplitQuat.conj_add, SplitQuat.mul_add_right, SplitQuat.smul_add]
    ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
  · dsimp only [cdMul, cdAdd]
    rw [SplitQuat.mul_add_right, SplitQuat.conj_add, SplitQuat.mul_add_left]
    ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring

private theorem cdMul_add_right (x y z : SplitQuat R a × SplitQuat R a) :
    cdMul (b := b) (cdAdd x y) z = cdAdd (cdMul (b := b) x z) (cdMul (b := b) y z) := by
  apply Prod.ext
  · dsimp only [cdMul, cdAdd]
    rw [SplitQuat.mul_add_right, SplitQuat.mul_add_left, SplitQuat.smul_add]
    ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
  · dsimp only [cdMul, cdAdd]
    rw [SplitQuat.mul_add_left, SplitQuat.mul_add_right]
    ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring

private theorem cdShear_add (s : InsepQuartic R a b) (x y : SplitQuat R a × SplitQuat R a) :
    cdShear s (cdAdd x y) = cdAdd (cdShear s x) (cdShear s y) := by
  apply Prod.ext <;> ext <;>
    dsimp only [cdShear, cdAdd, SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
      QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1] <;> ring

private def cdE0 (u : QuadAlg R a) : SplitQuat R a × SplitQuat R a := (⟨u, 0⟩, ⟨0, 0⟩)
private def cdE1 (u : QuadAlg R a) : SplitQuat R a × SplitQuat R a := (⟨0, u⟩, ⟨0, 0⟩)
private def cdE2 (u : QuadAlg R a) : SplitQuat R a × SplitQuat R a := (⟨0, 0⟩, ⟨u, 0⟩)
private def cdE3 (u : QuadAlg R a) : SplitQuat R a × SplitQuat R a := (⟨0, 0⟩, ⟨0, u⟩)

private theorem cd_decomp (z : SplitQuat R a × SplitQuat R a) :
    z = cdAdd (cdAdd (cdE0 z.1.pa) (cdE1 z.1.pb)) (cdAdd (cdE2 z.2.pa) (cdE3 z.2.pb)) := by
  apply Prod.ext <;> ext <;>
    simp [cdAdd, cdE0, cdE1, cdE2, cdE3, SplitQuat.add]

variable [CharP R 2]

private theorem toCD_ofCD (z : SplitQuat R a × SplitQuat R a) : toCD (b := b) (ofCD z) = z := by
  apply Prod.ext <;> ext <;> dsimp only [toCD, ofCD] <;> char2_ring

private theorem ofCD_toCD (x : SplitOct (InsepQuartic R a b)) : ofCD (toCD x) = x := by
  apply Prod.ext <;> ext <;> dsimp only [toCD, ofCD] <;> char2_ring

private theorem octNorm_eq_cdNorm (x : SplitOct (InsepQuartic R a b)) :
    octNorm InsepQuartic.sqMap InsepQuartic.coord0Linear x =
      SplitQuat.norm (toCD x).1 + b * SplitQuat.norm (toCD x).2 := by
  dsimp only [octNorm, InsepQuartic.sqMap, InsepQuartic.coord0Linear, LinearMap.coe_mk,
    AddHom.coe_mk, InsepQuartic.mul_c0, toCD, SplitQuat.norm, QuadAlg.sq1, QuadAlg.mul_x0]
  char2_ring

private theorem cdMul_norm (x y : SplitQuat R a × SplitQuat R a) :
    SplitQuat.norm (cdMul (b := b) x y).1 + b * SplitQuat.norm (cdMul (b := b) x y).2 =
      (SplitQuat.norm x.1 + b * SplitQuat.norm x.2) *
      (SplitQuat.norm y.1 + b * SplitQuat.norm y.2) := by
  dsimp only [cdMul]
  rw [SplitQuat.norm_add, SplitQuat.norm_add, SplitQuat.norm_mul, SplitQuat.norm_smul,
    SplitQuat.norm_mul, SplitQuat.norm_conj, SplitQuat.norm_mul, SplitQuat.norm_mul,
    SplitQuat.norm_conj, SplitQuat.mul_smul_right, SplitQuat.trace_smul]
  have htr : SplitQuat.trace (SplitQuat.mul (SplitQuat.conj (SplitQuat.mul x.1 y.1))
        (SplitQuat.mul (SplitQuat.conj y.2) x.2)) =
      SplitQuat.trace (SplitQuat.mul (SplitQuat.conj (SplitQuat.mul y.2 x.1))
        (SplitQuat.mul x.2 (SplitQuat.conj y.1))) := by
    rw [SplitQuat.conj_mul, SplitQuat.conj_mul, SplitQuat.mul_assoc,
      SplitQuat.trace_mul_comm (SplitQuat.conj y.1), SplitQuat.mul_assoc, SplitQuat.mul_assoc,
      SplitQuat.mul_assoc]
  rw [htr]
  char2_ring

/-- `(1, 0)` is a left identity for `octMul`. -/
theorem octMul_one_left (x : SplitOct (InsepQuartic R a b)) :
    octMul (1, 0) x = x := by
  unfold octMul
  have h1 : toCD ((1, 0) : SplitOct (InsepQuartic R a b)) =
      (SplitQuat.one (R := R) (a := a), SplitQuat.zero) := by
    apply Prod.ext <;> ext <;> simp [toCD, SplitQuat.one, SplitQuat.zero]
  rw [h1]
  have hcd : cdMul (b := b) (SplitQuat.one, SplitQuat.zero) (toCD x) = toCD x := by
    apply Prod.ext
    · dsimp only [cdMul]
      rw [SplitQuat.one_mul, SplitQuat.mul_zero]
      have hz : SplitQuat.smul b (SplitQuat.zero (R := R) (a := a)) = SplitQuat.zero := by
        ext <;> simp [SplitQuat.smul, SplitQuat.zero]
      rw [hz, SplitQuat.add_zero]
    · dsimp only [cdMul]
      rw [SplitQuat.mul_one, SplitQuat.zero_mul, SplitQuat.add_zero]
  rw [hcd, ofCD_toCD]

/-- `(1, 0)` is a right identity for `octMul`. -/
theorem octMul_one_right (x : SplitOct (InsepQuartic R a b)) :
    octMul x (1, 0) = x := by
  unfold octMul
  have h1 : toCD ((1, 0) : SplitOct (InsepQuartic R a b)) =
      (SplitQuat.one (R := R) (a := a), SplitQuat.zero) := by
    apply Prod.ext <;> ext <;> simp [toCD, SplitQuat.one, SplitQuat.zero]
  rw [h1]
  have hcd : cdMul (b := b) (toCD x) (SplitQuat.one, SplitQuat.zero) = toCD x := by
    apply Prod.ext
    · dsimp only [cdMul]
      rw [SplitQuat.mul_one, SplitQuat.conj_zero, SplitQuat.zero_mul]
      have hz : SplitQuat.smul b (SplitQuat.zero (R := R) (a := a)) = SplitQuat.zero := by
        ext <;> simp [SplitQuat.smul, SplitQuat.zero]
      rw [hz, SplitQuat.add_zero]
    · dsimp only [cdMul]
      rw [SplitQuat.zero_mul, SplitQuat.conj_one, SplitQuat.mul_one, SplitQuat.zero_add]
  rw [hcd, ofCD_toCD]

/-- Composition algebra law: `octNorm (octMul x y) = octNorm x * octNorm y`. -/
theorem octMul_norm (x y : SplitOct (InsepQuartic R a b)) :
    octNorm InsepQuartic.sqMap InsepQuartic.coord0Linear (octMul x y) =
      octNorm InsepQuartic.sqMap InsepQuartic.coord0Linear x *
      octNorm InsepQuartic.sqMap InsepQuartic.coord0Linear y := by
  rw [octNorm_eq_cdNorm, octNorm_eq_cdNorm, octNorm_eq_cdNorm, octMul, toCD_ofCD]
  exact cdMul_norm (toCD x) (toCD y)

/-- Quadratic algebra law: `x * x + tr(x) • x + N(x) • 1 = 0`. -/
theorem octMul_quadratic (x : SplitOct (InsepQuartic R a b)) :
    octMul x x +
      octTrace InsepQuartic.coord0Linear x • x +
      octNorm InsepQuartic.sqMap InsepQuartic.coord0Linear x • ((1, 0) : SplitOct (InsepQuartic R a b)) = 0 := by
  have hsq : ∀ p : SplitQuat R a,
      SplitQuat.mul p p = SplitQuat.add (SplitQuat.smul (SplitQuat.trace p) p)
        (SplitQuat.smul (SplitQuat.norm p) SplitQuat.one) := by
    intro p
    have hc : SplitQuat.conj p = SplitQuat.add p (SplitQuat.smul (SplitQuat.trace p) SplitQuat.one) := by
      ext <;> dsimp only [SplitQuat.add, SplitQuat.conj, SplitQuat.smul, SplitQuat.trace,
        SplitQuat.one, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.smul_x0,
        QuadAlg.smul_x1, QuadAlg.one_x0, QuadAlg.one_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
        char2_ring
    have hm := SplitQuat.mul_conj_self p
    rw [hc, SplitQuat.mul_add_left, SplitQuat.mul_smul_right, SplitQuat.mul_one] at hm
    have hadd := congrArg (fun u => SplitQuat.add u (SplitQuat.smul (SplitQuat.trace p) p)) hm
    rw [SplitQuat.add_assoc, SplitQuat.add_self, SplitQuat.add_zero, SplitQuat.add_comm] at hadd
    exact hadd
  have hcd_sq : ∀ z : SplitQuat R a × SplitQuat R a,
      cdMul (b := b) z z =
        (SplitQuat.add (SplitQuat.smul (SplitQuat.trace z.1) z.1)
          (SplitQuat.smul (SplitQuat.norm z.1 + b * SplitQuat.norm z.2) SplitQuat.one),
         SplitQuat.smul (SplitQuat.trace z.1) z.2) := by
    intro ⟨p, q⟩
    apply Prod.ext
    · dsimp only [cdMul]
      rw [hsq p, SplitQuat.conj_mul_self, SplitQuat.smul_smul, SplitQuat.add_assoc,
        ← SplitQuat.add_smul]
    · dsimp only [cdMul]
      rw [← SplitQuat.mul_add_left, SplitQuat.add_conj, SplitQuat.mul_smul_right,
        SplitQuat.mul_one]
  have htr : octTrace InsepQuartic.coord0Linear x = SplitQuat.trace (toCD x).1 := rfl
  rw [← ofCD_toCD (octMul x x + _ + _)]
  rw [toCD_add, toCD_add, toCD_smul, toCD_smul, octMul, toCD_ofCD, hcd_sq, htr, octNorm_eq_cdNorm]
  have h1 : toCD ((1, 0) : SplitOct (InsepQuartic R a b)) = (SplitQuat.one, SplitQuat.zero) := by
    apply Prod.ext <;> ext <;> simp [toCD, SplitQuat.one, SplitQuat.zero]
  rw [h1]
  have hcd0 : (SplitQuat.add
        (SplitQuat.add
          (SplitQuat.add (SplitQuat.smul (SplitQuat.trace (toCD x).1) (toCD x).1)
            (SplitQuat.smul (SplitQuat.norm (toCD x).1 + b * SplitQuat.norm (toCD x).2) SplitQuat.one))
          (SplitQuat.smul (SplitQuat.trace (toCD x).1) (toCD x).1))
        (SplitQuat.smul (SplitQuat.norm (toCD x).1 + b * SplitQuat.norm (toCD x).2) SplitQuat.one),
      SplitQuat.add
        (SplitQuat.add (SplitQuat.smul (SplitQuat.trace (toCD x).1) (toCD x).2)
          (SplitQuat.smul (SplitQuat.trace (toCD x).1) (toCD x).2))
        (SplitQuat.smul (SplitQuat.norm (toCD x).1 + b * SplitQuat.norm (toCD x).2) SplitQuat.zero)) =
      (SplitQuat.zero, SplitQuat.zero) := by
    apply Prod.ext <;> ext <;>
      dsimp only [SplitQuat.add, SplitQuat.smul, SplitQuat.zero, QuadAlg.add_x0, QuadAlg.add_x1,
        QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  rw [hcd0]
  apply Prod.ext <;> ext <;> simp [ofCD, SplitQuat.zero]

/-- Left alternative law for the split octonions: `x * (x * y) = (x * x) * y`. -/
theorem octMul_left_alt (x y : SplitOct (InsepQuartic R a b)) :
    octMul x (octMul x y) = octMul (octMul x x) y := by
  unfold octMul
  rw [toCD_ofCD, toCD_ofCD]
  congr 1
  rcases toCD x with ⟨p, q⟩
  rcases toCD y with ⟨r, u⟩
  have h1 : (cdMul (b := b) (p, q) (cdMul (b := b) (p, q) (r, u))).1 =
      (cdMul (b := b) (cdMul (b := b) (p, q) (p, q)) (r, u)).1 := by
    dsimp only [cdMul]
    rw [SplitQuat.mul_add_left, SplitQuat.mul_smul_right, SplitQuat.conj_add,
      SplitQuat.conj_mul, SplitQuat.conj_mul, SplitQuat.conj_conj,
      SplitQuat.mul_add_right, SplitQuat.smul_add,
      ← SplitQuat.mul_assoc p p r,
      SplitQuat.mul_assoc (SplitQuat.conj p) (SplitQuat.conj u) q,
      SplitQuat.mul_assoc r (SplitQuat.conj q) q,
      SplitQuat.conj_mul_self, SplitQuat.mul_smul_right, SplitQuat.mul_one,
      SplitQuat.mul_add_right, SplitQuat.mul_smul_left, SplitQuat.mul_smul_left,
      SplitQuat.one_mul, ← SplitQuat.mul_add_left (p := q), SplitQuat.add_conj,
      SplitQuat.mul_smul_right, SplitQuat.mul_one, SplitQuat.mul_smul_right,
      SplitQuat.smul_smul, SplitQuat.smul_smul]
    have hmid : SplitQuat.add (SplitQuat.mul p (SplitQuat.mul (SplitQuat.conj u) q))
          (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.mul (SplitQuat.conj u) q)) =
        SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul (SplitQuat.conj u) q) := by
      rw [← SplitQuat.mul_add_right, SplitQuat.add_conj, SplitQuat.mul_smul_left, SplitQuat.one_mul]
    calc SplitQuat.add
          (SplitQuat.add (SplitQuat.mul (SplitQuat.mul p p) r)
            (SplitQuat.smul b (SplitQuat.mul p (SplitQuat.mul (SplitQuat.conj u) q))))
          (SplitQuat.add
            (SplitQuat.smul b (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.mul (SplitQuat.conj u) q)))
            (SplitQuat.smul (b * SplitQuat.norm q) r))
        = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul (SplitQuat.mul p p) r)
              (SplitQuat.smul (b * SplitQuat.norm q) r))
            (SplitQuat.smul b (SplitQuat.add
              (SplitQuat.mul p (SplitQuat.mul (SplitQuat.conj u) q))
              (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.mul (SplitQuat.conj u) q)))) := by
          rw [SplitQuat.smul_add]
          ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
      _ = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul (SplitQuat.mul p p) r)
              (SplitQuat.smul (b * SplitQuat.norm q) r))
            (SplitQuat.smul (b * SplitQuat.trace p) (SplitQuat.mul (SplitQuat.conj u) q)) := by
          rw [hmid, SplitQuat.smul_smul]
  have h2 : (cdMul (b := b) (p, q) (cdMul (b := b) (p, q) (r, u))).2 =
      (cdMul (b := b) (cdMul (b := b) (p, q) (p, q)) (r, u)).2 := by
    dsimp only [cdMul]
    rw [SplitQuat.mul_add_right, SplitQuat.conj_add, SplitQuat.conj_mul, SplitQuat.conj_smul,
      SplitQuat.conj_mul, SplitQuat.conj_conj, SplitQuat.mul_add_left, SplitQuat.mul_smul_right,
      SplitQuat.mul_assoc u p p,
      ← SplitQuat.mul_assoc q (SplitQuat.conj r) (SplitQuat.conj p),
      ← SplitQuat.mul_assoc q (SplitQuat.conj q) u, SplitQuat.mul_conj_self,
      SplitQuat.mul_smul_left, SplitQuat.one_mul, SplitQuat.smul_smul,
      SplitQuat.mul_add_left, SplitQuat.mul_smul_right, SplitQuat.conj_mul_self,
      SplitQuat.mul_smul_right, SplitQuat.mul_one, SplitQuat.smul_smul,
      ← SplitQuat.mul_add_left (p := q), SplitQuat.add_conj, SplitQuat.mul_smul_right,
      SplitQuat.mul_one, SplitQuat.mul_smul_left]
    have hmid : SplitQuat.add (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) p)
          (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) (SplitQuat.conj p)) =
        SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul q (SplitQuat.conj r)) := by
      rw [← SplitQuat.mul_add_left, SplitQuat.add_conj, SplitQuat.mul_smul_right, SplitQuat.mul_one]
    calc SplitQuat.add
          (SplitQuat.add (SplitQuat.mul u (SplitQuat.mul p p))
            (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) p))
          (SplitQuat.add (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) (SplitQuat.conj p))
            (SplitQuat.smul (b * SplitQuat.norm q) u))
        = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul u (SplitQuat.mul p p))
              (SplitQuat.smul (b * SplitQuat.norm q) u))
            (SplitQuat.add (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) p)
              (SplitQuat.mul (SplitQuat.mul q (SplitQuat.conj r)) (SplitQuat.conj p))) := by
          ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
      _ = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul u (SplitQuat.mul p p))
              (SplitQuat.smul (b * SplitQuat.norm q) u))
            (SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul q (SplitQuat.conj r))) := by
          rw [hmid]
  exact Prod.ext h1 h2

/-- Right alternative law for the split octonions: `(y * x) * x = y * (x * x)`. -/
theorem octMul_right_alt (y x : SplitOct (InsepQuartic R a b)) :
    octMul (octMul y x) x = octMul y (octMul x x) := by
  unfold octMul
  rw [toCD_ofCD, toCD_ofCD]
  congr 1
  rcases toCD x with ⟨p, q⟩
  rcases toCD y with ⟨r, u⟩
  have h1 : (cdMul (b := b) (cdMul (b := b) (r, u) (p, q)) (p, q)).1 =
      (cdMul (b := b) (r, u) (cdMul (b := b) (p, q) (p, q))).1 := by
    dsimp only [cdMul]
    rw [SplitQuat.mul_add_right, SplitQuat.mul_smul_left, SplitQuat.mul_add_left,
      SplitQuat.smul_add, SplitQuat.mul_assoc r p p,
      ← SplitQuat.mul_assoc (SplitQuat.conj q) q r, SplitQuat.conj_mul_self,
      SplitQuat.mul_smul_left, SplitQuat.one_mul, SplitQuat.smul_smul,
      SplitQuat.mul_add_left, SplitQuat.mul_smul_right, SplitQuat.mul_smul_right,
      SplitQuat.mul_one, SplitQuat.smul_smul,
      ← SplitQuat.mul_add_left (p := q), SplitQuat.add_conj,
      SplitQuat.mul_smul_right, SplitQuat.mul_one, SplitQuat.conj_smul,
      SplitQuat.mul_smul_left, SplitQuat.smul_smul]
    have hmid : SplitQuat.add (SplitQuat.mul (SplitQuat.mul (SplitQuat.conj q) u) p)
          (SplitQuat.mul (SplitQuat.mul (SplitQuat.conj q) u) (SplitQuat.conj p)) =
        SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul (SplitQuat.conj q) u) := by
      rw [← SplitQuat.mul_add_left, SplitQuat.add_conj, SplitQuat.mul_smul_right, SplitQuat.mul_one]
    calc SplitQuat.add
          (SplitQuat.add (SplitQuat.mul r (SplitQuat.mul p p))
            (SplitQuat.smul b (SplitQuat.mul (SplitQuat.mul (SplitQuat.conj q) u) p)))
          (SplitQuat.add (SplitQuat.smul (b * SplitQuat.norm q) r)
            (SplitQuat.smul b (SplitQuat.mul (SplitQuat.conj q) (SplitQuat.mul u (SplitQuat.conj p)))))
        = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul r (SplitQuat.mul p p))
              (SplitQuat.smul (b * SplitQuat.norm q) r))
            (SplitQuat.smul b (SplitQuat.add
              (SplitQuat.mul (SplitQuat.mul (SplitQuat.conj q) u) p)
              (SplitQuat.mul (SplitQuat.mul (SplitQuat.conj q) u) (SplitQuat.conj p)))) := by
          rw [SplitQuat.mul_assoc (SplitQuat.conj q) u (SplitQuat.conj p), SplitQuat.smul_add]
          ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
      _ = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul r (SplitQuat.mul p p))
              (SplitQuat.smul (b * SplitQuat.norm q) r))
            (SplitQuat.smul (b * SplitQuat.trace p) (SplitQuat.mul (SplitQuat.conj q) u)) := by
          rw [hmid, SplitQuat.smul_smul]
  have h2 : (cdMul (b := b) (cdMul (b := b) (r, u) (p, q)) (p, q)).2 =
      (cdMul (b := b) (r, u) (cdMul (b := b) (p, q) (p, q))).2 := by
    dsimp only [cdMul]
    rw [SplitQuat.mul_add_left, SplitQuat.mul_smul_right, SplitQuat.mul_add_right,
      ← SplitQuat.mul_assoc q (SplitQuat.conj q) u, SplitQuat.mul_conj_self,
      SplitQuat.mul_smul_left, SplitQuat.one_mul, SplitQuat.smul_smul,
      ← SplitQuat.mul_assoc q r p, SplitQuat.mul_assoc u (SplitQuat.conj p) (SplitQuat.conj p),
      ← SplitQuat.mul_add_left (p := q), SplitQuat.add_conj,
      SplitQuat.mul_smul_right, SplitQuat.mul_one, SplitQuat.mul_smul_left,
      SplitQuat.conj_add, SplitQuat.conj_mul, SplitQuat.conj_smul, SplitQuat.conj_mul_self,
      SplitQuat.conj_smul, SplitQuat.conj_one, SplitQuat.mul_add_left,
      SplitQuat.mul_smul_right, SplitQuat.mul_smul_right, SplitQuat.mul_one, SplitQuat.smul_smul]
    have hmid : SplitQuat.add (SplitQuat.mul (SplitQuat.mul q r) p)
          (SplitQuat.mul (SplitQuat.mul q r) (SplitQuat.conj p)) =
        SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul q r) := by
      rw [← SplitQuat.mul_add_left, SplitQuat.add_conj, SplitQuat.mul_smul_right, SplitQuat.mul_one]
    calc SplitQuat.add
          (SplitQuat.add (SplitQuat.mul (SplitQuat.mul q r) p)
            (SplitQuat.smul (b * SplitQuat.norm q) u))
          (SplitQuat.add (SplitQuat.mul (SplitQuat.mul q r) (SplitQuat.conj p))
            (SplitQuat.mul u (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.conj p))))
        = SplitQuat.add
            (SplitQuat.add (SplitQuat.mul (SplitQuat.mul q r) p)
              (SplitQuat.mul (SplitQuat.mul q r) (SplitQuat.conj p)))
            (SplitQuat.add (SplitQuat.mul u (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.conj p)))
              (SplitQuat.smul (b * SplitQuat.norm q) u)) := by
          ext <;> dsimp only [SplitQuat.add, QuadAlg.add_x0, QuadAlg.add_x1] <;> ring
      _ = SplitQuat.add (SplitQuat.smul (SplitQuat.trace p) (SplitQuat.mul q r))
            (SplitQuat.add (SplitQuat.mul u (SplitQuat.mul (SplitQuat.conj p) (SplitQuat.conj p)))
              (SplitQuat.smul (b * SplitQuat.norm q) u)) := by
          rw [hmid]
  exact Prod.ext h1 h2

private theorem cdShear_mul_E0 (s : InsepQuartic R a b) (u : QuadAlg R a)
    (Y : SplitQuat R a × SplitQuat R a) :
    cdShear s (cdMul (b := b) (cdE0 u) Y) = cdMul (b := b) (cdShear s (cdE0 u)) (cdShear s Y) := by
  have h1 : ∀ v, cdShear s (cdMul (b := b) (cdE0 u) (cdE0 v)) =
      cdMul (b := b) (cdShear s (cdE0 u)) (cdShear s (cdE0 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE0, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h2 : ∀ v, cdShear s (cdMul (b := b) (cdE0 u) (cdE1 v)) =
      cdMul (b := b) (cdShear s (cdE0 u)) (cdShear s (cdE1 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE0, cdE1, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h3 : ∀ v, cdShear s (cdMul (b := b) (cdE0 u) (cdE2 v)) =
      cdMul (b := b) (cdShear s (cdE0 u)) (cdShear s (cdE2 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE0, cdE2, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h4 : ∀ v, cdShear s (cdMul (b := b) (cdE0 u) (cdE3 v)) =
      cdMul (b := b) (cdShear s (cdE0 u)) (cdShear s (cdE3 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE0, cdE3, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  rw [cd_decomp Y]
  simp only [cdMul_add_left, cdShear_add]
  rw [h1, h2, h3, h4]

private theorem cdShear_mul_E2 (s : InsepQuartic R a b) (u : QuadAlg R a)
    (Y : SplitQuat R a × SplitQuat R a) :
    cdShear s (cdMul (b := b) (cdE2 u) Y) = cdMul (b := b) (cdShear s (cdE2 u)) (cdShear s Y) := by
  have h1 : ∀ v, cdShear s (cdMul (b := b) (cdE2 u) (cdE0 v)) =
      cdMul (b := b) (cdShear s (cdE2 u)) (cdShear s (cdE0 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE2, cdE0, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h2 : ∀ v, cdShear s (cdMul (b := b) (cdE2 u) (cdE1 v)) =
      cdMul (b := b) (cdShear s (cdE2 u)) (cdShear s (cdE1 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE2, cdE1, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h3 : ∀ v, cdShear s (cdMul (b := b) (cdE2 u) (cdE2 v)) =
      cdMul (b := b) (cdShear s (cdE2 u)) (cdShear s (cdE2 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE2, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h4 : ∀ v, cdShear s (cdMul (b := b) (cdE2 u) (cdE3 v)) =
      cdMul (b := b) (cdShear s (cdE2 u)) (cdShear s (cdE3 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE2, cdE3, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  rw [cd_decomp Y]
  simp only [cdMul_add_left, cdShear_add]
  rw [h1, h2, h3, h4]

private theorem cdShear_mul_E1 {s : InsepQuartic R a b}
    (hs0_sq : s.c0 ^ 2 = s.c0 + a * s.c1 ^ 2 + b * s.c2 ^ 2 + a * b * s.c3 ^ 2)
    (u : QuadAlg R a) (Y : SplitQuat R a × SplitQuat R a) :
    cdShear s (cdMul (b := b) (cdE1 u) Y) = cdMul (b := b) (cdShear s (cdE1 u)) (cdShear s Y) := by
  have h1 : ∀ v, cdShear s (cdMul (b := b) (cdE1 u) (cdE0 v)) =
      cdMul (b := b) (cdShear s (cdE1 u)) (cdShear s (cdE0 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE1, cdE0, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h2 : ∀ v, cdShear s (cdMul (b := b) (cdE1 u) (cdE1 v)) =
      cdMul (b := b) (cdShear s (cdE1 u)) (cdShear s (cdE1 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE1, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring_sq hs0_sq
  have h3 : ∀ v, cdShear s (cdMul (b := b) (cdE1 u) (cdE2 v)) =
      cdMul (b := b) (cdShear s (cdE1 u)) (cdShear s (cdE2 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE1, cdE2, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h4 : ∀ v, cdShear s (cdMul (b := b) (cdE1 u) (cdE3 v)) =
      cdMul (b := b) (cdShear s (cdE1 u)) (cdShear s (cdE3 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE1, cdE3, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring_sq hs0_sq
  rw [cd_decomp Y]
  simp only [cdMul_add_left, cdShear_add]
  rw [h1, h2, h3, h4]

private theorem cdShear_mul_E3 {s : InsepQuartic R a b}
    (hs0_sq : s.c0 ^ 2 = s.c0 + a * s.c1 ^ 2 + b * s.c2 ^ 2 + a * b * s.c3 ^ 2)
    (u : QuadAlg R a) (Y : SplitQuat R a × SplitQuat R a) :
    cdShear s (cdMul (b := b) (cdE3 u) Y) = cdMul (b := b) (cdShear s (cdE3 u)) (cdShear s Y) := by
  have h1 : ∀ v, cdShear s (cdMul (b := b) (cdE3 u) (cdE0 v)) =
      cdMul (b := b) (cdShear s (cdE3 u)) (cdShear s (cdE0 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE3, cdE0, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h2 : ∀ v, cdShear s (cdMul (b := b) (cdE3 u) (cdE1 v)) =
      cdMul (b := b) (cdShear s (cdE3 u)) (cdShear s (cdE1 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE3, cdE1, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring_sq hs0_sq
  have h3 : ∀ v, cdShear s (cdMul (b := b) (cdE3 u) (cdE2 v)) =
      cdMul (b := b) (cdShear s (cdE3 u)) (cdShear s (cdE2 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE3, cdE2, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring
  have h4 : ∀ v, cdShear s (cdMul (b := b) (cdE3 u) (cdE3 v)) =
      cdMul (b := b) (cdShear s (cdE3 u)) (cdShear s (cdE3 v)) := fun v => by
    apply Prod.ext <;> ext <;>
      dsimp only [cdShear, cdMul, cdE3, SplitQuat.add, SplitQuat.mul, SplitQuat.conj,
        SplitQuat.smul, QuadAlg.emb, QuadAlg.add_x0, QuadAlg.add_x1, QuadAlg.mul_x0,
        QuadAlg.mul_x1, QuadAlg.smul_x0, QuadAlg.smul_x1, QuadAlg.zero_x0, QuadAlg.zero_x1] <;>
      char2_ring_sq hs0_sq
  rw [cd_decomp Y]
  simp only [cdMul_add_left, cdShear_add]
  rw [h1, h2, h3, h4]

/-- Main `G₂`-automorphism theorem (`lem:chow`, `cohomology.tex` L2490–2499):
for EVERY commutative characteristic-2 ring `R`, EVERY `a, b : R`, and EVERY
`s ∈ D(R)` (`s.sqMap = s.c0`), the shear `g_s(u + v j) = (u + v s) + v j` is an
explicit involutory algebra automorphism of the split octonion algebra
`(SplitOct (InsepQuartic R a b), octMul)` — i.e., `g_s ∈ Aut(O)(R) = G₂(R)`! -/
theorem octShear_mul {s : InsepQuartic R a b}
    (hs : InsepQuartic.sqMap s = InsepQuartic.coord0Linear s)
    (x y : SplitOct (InsepQuartic R a b)) :
    octShear (F := R) s (octMul x y) =
      octMul (octShear (F := R) s x) (octShear (F := R) s y) := by
  have hs0_sq : s.c0 ^ 2 = s.c0 + a * s.c1 ^ 2 + b * s.c2 ^ 2 + a * b * s.c3 ^ 2 := by
    have hsum : s.c0 ^ 2 + a * s.c1 ^ 2 + b * s.c2 ^ 2 + a * b * s.c3 ^ 2 + s.c0 = 0 := by
      have h' : InsepQuartic.sqMap s + s.c0 = 0 := by
        rw [hs]; exact CharTwo.add_self_eq_zero _
      exact h'
    apply CharTwo.add_eq_zero.mp
    rw [← hsum]
    char2_ring
  unfold octMul
  rw [← ofCD_toCD (octShear (F := R) s _), toCD_octShear, toCD_ofCD, toCD_octShear, toCD_octShear]
  congr 1
  conv_lhs => rw [cd_decomp (toCD x)]
  conv_rhs => rw [cd_decomp (toCD x)]
  simp only [cdMul_add_right, cdShear_add]
  rw [cdShear_mul_E0, cdShear_mul_E1 hs0_sq, cdShear_mul_E2, cdShear_mul_E3 hs0_sq]

end CayleyDicksonOctonions

/-! #### Transversality at the origin (`lem:chow`, `cohomology.tex` L2504–2508) -/

section Transversality

/-- Functor-of-points transversality at the origin: over EVERY `F`-algebra `R` (not necessarily
reduced!), for any nonzero `v ∈ InsepQuartic F a b` (in particular any `0 ≠ v ∈ ker ℓ`),
the condition that `g_s(0, v_R) = (v_R * s, v_R)` lies in `K_R j = {0} × K_R` holds
if and only if `s = 0`. -/
theorem octShear_transversal_points {F R : Type} [Field F] [CharP F 2] [CommRing R] [Algebra F R]
    {a b : F} (haniso : PurelyInsepQuadFormAniso a b)
    {v : InsepQuartic F a b} (hv : v ≠ 0)
    (s : InsepQuartic R (algebraMap F R a) (algebraMap F R b)) :
    (octShear (F := R) s (0, InsepQuartic.map (algebraMap F R) v)).1 = 0 ↔ s = 0 := by
  let : Field (InsepQuartic F a b) := InsepQuartic.fieldOfAniso haniso
  let vInv : InsepQuartic F a b := v⁻¹
  have hmul_inv : vInv * v = 1 := inv_mul_cancel₀ hv
  let vR : InsepQuartic R (algebraMap F R a) (algebraMap F R b) :=
    InsepQuartic.map (algebraMap F R) v
  let vInvR : InsepQuartic R (algebraMap F R a) (algebraMap F R b) :=
    InsepQuartic.map (algebraMap F R) vInv
  have hmul_invR : vInvR * vR = 1 := by
    rw [← map_mul, hmul_inv, map_one]
  change 0 + vR * s = 0 ↔ s = 0
  rw [zero_add]
  constructor
  · intro h0
    calc s = 1 * s := (one_mul s).symm
      _ = (vInvR * vR) * s := by rw [hmul_invR]
      _ = vInvR * (vR * s) := mul_assoc _ _ _
      _ = vInvR * 0 := by rw [h0]
      _ = 0 := mul_zero _
  · rintro rfl
    exact mul_zero vR

/-- Scheme-theoretic transversality in the coordinate ring `ChowThreefoldCoord F a b c₁ c₂ c₃`:
for any nonzero `v ∈ InsepQuartic F a b`, the ideal cut out by the four coordinate functions of
`v * s` equals the maximal ideal of the origin `(X₀, X₁, X₂, X₃)`. -/
theorem chowThreefold_origin_pullback_eq_maxIdeal {F : Type} [Field F] [CharP F 2]
    {a b c₁ c₂ c₃ : F} (haniso : PurelyInsepQuadFormAniso a b)
    {v : InsepQuartic F a b} (hv : v ≠ 0) :
    let mk : MvPolynomial (Fin 4) F →ₐ[F] ChowThreefoldCoord F a b c₁ c₂ c₃ :=
      Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 c₁ c₂ c₃})
    let sUniv : InsepQuartic (ChowThreefoldCoord F a b c₁ c₂ c₃)
        (algebraMap F _ a) (algebraMap F _ b) :=
      ⟨mk (X 0), mk (X 1), mk (X 2), mk (X 3)⟩
    let vs := InsepQuartic.map (algebraMap F (ChowThreefoldCoord F a b c₁ c₂ c₃)) v * sUniv
    Ideal.span ({vs.c0, vs.c1, vs.c2, vs.c3} : Set (ChowThreefoldCoord F a b c₁ c₂ c₃)) =
      Ideal.span ({mk (X 0), mk (X 1), mk (X 2), mk (X 3)} :
        Set (ChowThreefoldCoord F a b c₁ c₂ c₃)) := by
  let : Field (InsepQuartic F a b) := InsepQuartic.fieldOfAniso haniso
  let mk : MvPolynomial (Fin 4) F →ₐ[F] ChowThreefoldCoord F a b c₁ c₂ c₃ :=
    Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 c₁ c₂ c₃})
  let sUniv : InsepQuartic (ChowThreefoldCoord F a b c₁ c₂ c₃)
      (algebraMap F _ a) (algebraMap F _ b) :=
    ⟨mk (X 0), mk (X 1), mk (X 2), mk (X 3)⟩
  let f := algebraMap F (ChowThreefoldCoord F a b c₁ c₂ c₃)
  let vR := InsepQuartic.map f v
  let vInvR := InsepQuartic.map f v⁻¹
  let vs := vR * sUniv
  have hmul_mem : ∀ (w z : InsepQuartic (ChowThreefoldCoord F a b c₁ c₂ c₃) (f a) (f b)),
      let J : Ideal (ChowThreefoldCoord F a b c₁ c₂ c₃) := Ideal.span {z.c0, z.c1, z.c2, z.c3}
      (w * z).c0 ∈ J ∧ (w * z).c1 ∈ J ∧ (w * z).c2 ∈ J ∧ (w * z).c3 ∈ J := by
    intro w z
    let J : Ideal (ChowThreefoldCoord F a b c₁ c₂ c₃) := Ideal.span {z.c0, z.c1, z.c2, z.c3}
    have h0 : z.c0 ∈ J := Ideal.subset_span (by simp)
    have h1 : z.c1 ∈ J := Ideal.subset_span (by simp)
    have h2 : z.c2 ∈ J := Ideal.subset_span (by simp)
    have h3 : z.c3 ∈ J := Ideal.subset_span (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact J.add_mem (J.add_mem (J.add_mem (J.mul_mem_left _ h0)
        (J.mul_mem_left _ h1)) (J.mul_mem_left _ h2)) (J.mul_mem_left _ h3)
    · exact J.add_mem (J.add_mem (J.add_mem (J.mul_mem_left _ h1)
        (J.mul_mem_left _ h0)) (J.mul_mem_left _ h3)) (J.mul_mem_left _ h2)
    · exact J.add_mem (J.add_mem (J.add_mem (J.mul_mem_left _ h2)
        (J.mul_mem_left _ h0)) (J.mul_mem_left _ h3)) (J.mul_mem_left _ h1)
    · exact J.add_mem (J.add_mem (J.add_mem (J.mul_mem_left _ h3)
        (J.mul_mem_left _ h0)) (J.mul_mem_left _ h2)) (J.mul_mem_left _ h1)
  have hback : vInvR * vs = sUniv := by
    dsimp only [vs, vInvR, vR]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
  apply le_antisymm
  · rw [Ideal.span_le]
    have hm := hmul_mem vR sUniv
    rintro x (rfl | rfl | rfl | rfl)
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2
  · rw [Ideal.span_le]
    have hm := hmul_mem vInvR vs
    rw [hback] at hm
    rintro x (rfl | rfl | rfl | rfl)
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2

/-- The quotient of `ChowThreefoldCoord F a b c₁ c₂ c₃` by the pullback ideal
`(vs.c0, vs.c1, vs.c2, vs.c3)` is `F`-algebra isomorphic to `F`:
the scheme-theoretic inverse image of `ℙ(V ∩ K j)` on `D` is precisely the reduced origin `{0}`. -/
def chowThreefold_mod_pullback_equiv {F : Type} [Field F] [CharP F 2]
    {a b c₁ c₂ c₃ : F} (haniso : PurelyInsepQuadFormAniso a b)
    {v : InsepQuartic F a b} (hv : v ≠ 0) :
    let mk : MvPolynomial (Fin 4) F →ₐ[F] ChowThreefoldCoord F a b c₁ c₂ c₃ :=
      Ideal.Quotient.mkₐ F (Ideal.span {chowPoly a b 1 c₁ c₂ c₃})
    let sUniv : InsepQuartic (ChowThreefoldCoord F a b c₁ c₂ c₃)
        (algebraMap F _ a) (algebraMap F _ b) :=
      ⟨mk (X 0), mk (X 1), mk (X 2), mk (X 3)⟩
    let vs := InsepQuartic.map (algebraMap F (ChowThreefoldCoord F a b c₁ c₂ c₃)) v * sUniv
    (ChowThreefoldCoord F a b c₁ c₂ c₃ ⧸
      Ideal.span ({vs.c0, vs.c1, vs.c2, vs.c3} : Set (ChowThreefoldCoord F a b c₁ c₂ c₃))) ≃ₐ[F] F := by
  let I : Ideal (MvPolynomial (Fin 4) F) := Ideal.span {chowPoly a b 1 c₁ c₂ c₃}
  let mk : MvPolynomial (Fin 4) F →ₐ[F] ChowThreefoldCoord F a b c₁ c₂ c₃ :=
    Ideal.Quotient.mkₐ F I
  let sUniv : InsepQuartic (ChowThreefoldCoord F a b c₁ c₂ c₃)
      (algebraMap F _ a) (algebraMap F _ b) :=
    ⟨mk (X 0), mk (X 1), mk (X 2), mk (X 3)⟩
  let vs := InsepQuartic.map (algebraMap F (ChowThreefoldCoord F a b c₁ c₂ c₃)) v * sUniv
  let J : Ideal (ChowThreefoldCoord F a b c₁ c₂ c₃) := Ideal.span {vs.c0, vs.c1, vs.c2, vs.c3}
  have hJ : J = Ideal.span ({mk (X 0), mk (X 1), mk (X 2), mk (X 3)} :
      Set (ChowThreefoldCoord F a b c₁ c₂ c₃)) :=
    chowThreefold_origin_pullback_eq_maxIdeal haniso hv
  let ev0Q : MvPolynomial (Fin 4) F →ₐ[F] F := MvPolynomial.aeval (0 : Fin 4 → F)
  have hev0_chow : ev0Q (chowPoly a b 1 c₁ c₂ c₃) = 0 := by
    simp [ev0Q, chowPoly]
  let ev0 : ChowThreefoldCoord F a b c₁ c₂ c₃ →ₐ[F] F :=
    Ideal.Quotient.liftₐ I ev0Q fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, hev0_chow, zero_mul]
  let fwd : (ChowThreefoldCoord F a b c₁ c₂ c₃ ⧸ J) →ₐ[F] F :=
    Ideal.Quotient.liftₐ J ev0 fun q hq => by
      rw [hJ] at hq
      have hle : Ideal.span ({mk (X 0), mk (X 1), mk (X 2), mk (X 3)} :
          Set (ChowThreefoldCoord F a b c₁ c₂ c₃)) ≤ RingHom.ker ev0.toRingHom := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl | rfl | rfl) <;> simp [ev0, ev0Q, mk]
      exact hle hq
  let bwd : F →ₐ[F] (ChowThreefoldCoord F a b c₁ c₂ c₃ ⧸ J) := Algebra.ofId F _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext
  · apply AlgHom.ext
    intro z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective F J z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective F I q
    change bwd (ev0Q p) = Ideal.Quotient.mkₐ F J (mk p)
    have hcomp : (bwd.comp ev0Q) = (Ideal.Quotient.mkₐ F J).comp mk := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, ev0Q, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hJ]
      fin_cases i <;> exact Ideal.subset_span (by simp)
    exact AlgHom.congr_fun hcomp p

end Transversality

end SplitOctonions

end

/-! ## Axiom Verification -/

#print axioms abstractVarietyIso_implies_stable
#print axioms a1Contractible_of_retract
#print axioms a1Contractible_of_equiv
#print axioms a1Contractible_of_mvPolynomial
#print axioms a1Contractible_of_natGraded
#print axioms cone_a1Contractible
#print axioms stableAbstractVarietyIso_implies_a1Contractible
#print axioms abstractVarietyIso_implies_a1Contractible
#print axioms nonPrincipal_invertible_extends_to_mvPolynomial
#print axioms mvPolynomial_not_ringEquiv_ufd
#print axioms pgl2_cone_mvPolynomial_equiv
#print axioms pgl2_not_stableRingIso
#print axioms pgl2_not_stableAbstractVarietyIso
#print axioms InsepQuartic.sqMap_zero
#print axioms InsepQuartic.sqMap_add
#print axioms InsepQuartic.sqMap_mul
#print axioms InsepQuartic.sq_eq_algebraMap
#print axioms InsepQuartic.finrank_eq_four
#print axioms InsepQuartic.sqMap_ne_zero
#print axioms InsepQuartic.fieldOfAniso
#print axioms InsepQuartic.evalRoots
#print axioms ratFunc2_purelyInsepQuadFormAniso
#print axioms aeval_chowPoly_eq_zero_iff
#print axioms chowPoly_pderiv_zero
#print axioms chowThreefold_iso_A3_of_roots
#print axioms chowThreefold_geom_iso_A3
#print axioms chowThreefold_infinity_no_odd_degree_point
#print axioms octShear_trace
#print axioms octNorm_zero_on_Kj
#print axioms octShear_involutive
#print axioms octBilin_eq
#print axioms octBilin_one_left
#print axioms octShear_norm
#print axioms octShear_bilin
#print axioms octTraceZero_polar_radical
#print axioms octTraceZero_finrank
#print axioms octMul_one_left
#print axioms octMul_one_right
#print axioms octMul_norm
#print axioms octMul_quadratic
#print axioms octMul_left_alt
#print axioms octMul_right_alt
#print axioms octShear_mul
#print axioms octShear_transversal_points
#print axioms chowThreefold_origin_pullback_eq_maxIdeal
#print axioms chowThreefold_mod_pullback_equiv

end CharTwo.ExtensionA204.ChowObstruction
