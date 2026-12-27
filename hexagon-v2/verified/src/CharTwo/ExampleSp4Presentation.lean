import CharTwo.ExampleSp4Cocycles
import Mathlib.Data.ZMod.Basic

/-!
# Presentation algebra `B' K`, grading, canonical map to cohomology, and cyclic mod-5 form

We define the presentation algebra `B' K` of Proposition 10.9 (`prop:spfour`):
the quotient of the polynomial algebra on the four degree-1 generators `v_i`
(`i : Fin 4`) and six degree-2 generators `p_{ij}` (`0 ≤ i < j ≤ 3`) by the
linear relation `p_{01} = p_{23}` and the five Plücker relations `eq:spfour`.

We establish:
1. Natural bigrading `(a, b)` in `(v, p)` and cohomological grading `q = a + 2b`,
   with well-defined homogeneous projections `bidegProj` and `degProj`.
2. Canonical graded `K`-algebra homomorphisms `presPolyH : B' K →ₐ[K] (group K).polyD.H`,
   `presH : B' K →ₐ[K] (group K).H`, and `presExt : B' K →ₐ[K] (group K).FirstExt`
   sending `v_i ↦ [Z_{ii}]` and `p_{ij} ↦ [Z_{ii} Z_{jj} + Z_{ij}^2]`.
3. The cyclic mod-5 isomorphism `toPent : B' K ≃ₐ[K] Pent K`, where `Pent K` is
   the `SPoly K`-algebra (`SPoly K = K[s₀, s₁=s₃, s₂, s₄]`) on `b₀, …, b₄`
   modulo `b_i b_{i+1} = s_{i-1} s_{i+1} + s_i b_{i+3}`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open MvPolynomial

/-- The 6 ordered pairs `(i, j)` in `Fin 4` with `i < j`. -/
abbrev Edge4 := {e : Fin 4 × Fin 4 // e.1 < e.2}

/-- The 10 abstract generators: `Sum.inl i` for `v_i` and `Sum.inr e` for `p_{e.1, e.2}`. -/
abbrev GenIdx := Fin 4 ⊕ Edge4

variable (K : Type) [Field K]

abbrev GenPoly := MvPolynomial GenIdx K

def vGen (i : Fin 4) : GenPoly K := X (Sum.inl i)

def pGen (i j : Fin 4) : GenPoly K :=
  if h : i < j then X (Sum.inr ⟨(i, j), h⟩)
  else if h' : j < i then X (Sum.inr ⟨(j, i), h'⟩)
  else 0

theorem pGen_symm (i j : Fin 4) : pGen K i j = pGen K j i := by
  unfold pGen
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [dite_eq_left hlt, dite_eq_right (not_lt_of_gt hlt), dite_eq_left hlt]
  · simp
  · rw [dite_eq_right (not_lt_of_gt hgt), dite_eq_left hgt, dite_eq_left hgt]

theorem pGen_diag (i : Fin 4) : pGen K i i = 0 := by
  simp [pGen]

def linRel : GenPoly K := pGen K 0 1 + pGen K 2 3

def cubRel (i j l : Fin 4) : GenPoly K :=
  vGen K i * pGen K j l + vGen K j * pGen K i l + vGen K l * pGen K i j

def quartRel : GenPoly K :=
  pGen K 0 1 * pGen K 2 3 + pGen K 0 2 * pGen K 1 3 + pGen K 0 3 * pGen K 1 2

def presIdeal : Ideal (GenPoly K) :=
  Ideal.span {linRel K, cubRel K 0 1 2, cubRel K 0 1 3, cubRel K 0 2 3, cubRel K 1 2 3, quartRel K}

/-- The presentation algebra `B' K` of Proposition 10.9. -/
abbrev B' := GenPoly K ⧸ presIdeal K

abbrev presMk : GenPoly K →ₐ[K] B' K := Ideal.Quotient.mkₐ K (presIdeal K)

def vB (i : Fin 4) : B' K := presMk K (vGen K i)
def pB (i j : Fin 4) : B' K := presMk K (pGen K i j)

theorem pB_symm (i j : Fin 4) : pB K i j = pB K j i :=
  congrArg (presMk K) (pGen_symm K i j)

theorem pB_diag (i : Fin 4) : pB K i i = 0 := by
  rw [pB, pGen_diag, map_zero]

private theorem presMk_mem_zero {f : GenPoly K} (hf : f ∈ presIdeal K) : presMk K f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hf

theorem pB_01_add_23 : pB K 0 1 + pB K 2 3 = 0 := by
  change presMk K (linRel K) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem pB_01_eq_23 [CharP K 2] : pB K 0 1 = pB K 2 3 := by
  have h := pB_01_add_23 K
  have hneg := eq_neg_of_add_eq_zero_left h
  rwa [neg_eq_self_alg K] at hneg

theorem B'_cubic_012 : vB K 0 * pB K 1 2 + vB K 1 * pB K 0 2 + vB K 2 * pB K 0 1 = 0 := by
  change presMk K (cubRel K 0 1 2) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem B'_cubic_013 : vB K 0 * pB K 1 3 + vB K 1 * pB K 0 3 + vB K 3 * pB K 0 1 = 0 := by
  change presMk K (cubRel K 0 1 3) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem B'_cubic_023 : vB K 0 * pB K 2 3 + vB K 2 * pB K 0 3 + vB K 3 * pB K 0 2 = 0 := by
  change presMk K (cubRel K 0 2 3) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem B'_cubic_123 : vB K 1 * pB K 2 3 + vB K 2 * pB K 1 3 + vB K 3 * pB K 1 2 = 0 := by
  change presMk K (cubRel K 1 2 3) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem B'_quartic : pB K 0 1 * pB K 2 3 + pB K 0 2 * pB K 1 3 + pB K 0 3 * pB K 1 2 = 0 := by
  change presMk K (quartRel K) = 0
  exact presMk_mem_zero K (Ideal.subset_span (by simp))

theorem B'_hom_ext {R : Type} [CommRing R] [Algebra K R] {f g : B' K →ₐ[K] R}
    (hv : ∀ i : Fin 4, f (vB K i) = g (vB K i))
    (hp : ∀ i j : Fin 4, i < j → f (pB K i j) = g (pB K i j)) : f = g := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  rintro (i | ⟨⟨i, j⟩, hij⟩)
  · exact hv i
  · change f (presMk K (X (Sum.inr ⟨(i, j), hij⟩))) = g (presMk K (X (Sum.inr ⟨(i, j), hij⟩)))
    have h : pGen K i j = X (Sum.inr ⟨(i, j), hij⟩) := dite_eq_left hij
    rw [← h]
    exact hp i j hij

/-- Universal property of `B' K` for any `K`-algebra `R`. -/
def liftB' {R : Type} [CommRing R] [Algebra K R]
    (v : Fin 4 → R) (p : Fin 4 → Fin 4 → R)
    (hlin : p 0 1 + p 2 3 = 0)
    (hc012 : v 0 * p 1 2 + v 1 * p 0 2 + v 2 * p 0 1 = 0)
    (hc013 : v 0 * p 1 3 + v 1 * p 0 3 + v 3 * p 0 1 = 0)
    (hc023 : v 0 * p 2 3 + v 2 * p 0 3 + v 3 * p 0 2 = 0)
    (hc123 : v 1 * p 2 3 + v 2 * p 1 3 + v 3 * p 1 2 = 0)
    (hq : p 0 1 * p 2 3 + p 0 2 * p 1 3 + p 0 3 * p 1 2 = 0) : B' K →ₐ[K] R := by
  let f : GenPoly K →ₐ[K] R :=
    MvPolynomial.aeval fun t : GenIdx =>
      match t with
      | Sum.inl i => v i
      | Sum.inr e => p e.val.1 e.val.2
  have hv (i : Fin 4) : f (vGen K i) = v i := MvPolynomial.aeval_X _ _
  have hp {i j : Fin 4} (h : i < j) : f (pGen K i j) = p i j := by
    rw [pGen, dite_eq_left h]; exact MvPolynomial.aeval_X _ _
  refine Ideal.Quotient.liftₐ (presIdeal K) f fun x hx => ?_
  have hle : presIdeal K ≤ RingHom.ker f.toRingHom := by
    rw [presIdeal, Ideal.span_le]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
    · change f (linRel K) = 0
      rw [linRel, map_add, hp (by decide), hp (by decide)]; exact hlin
    · change f (cubRel K 0 1 2) = 0
      rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv,
        hp (by decide), hp (by decide), hp (by decide)]; exact hc012
    · change f (cubRel K 0 1 3) = 0
      rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv,
        hp (by decide), hp (by decide), hp (by decide)]; exact hc013
    · change f (cubRel K 0 2 3) = 0
      rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv,
        hp (by decide), hp (by decide), hp (by decide)]; exact hc023
    · change f (cubRel K 1 2 3) = 0
      rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv,
        hp (by decide), hp (by decide), hp (by decide)]; exact hc123
    · change f (quartRel K) = 0
      rw [quartRel, map_add, map_add, map_mul, map_mul, map_mul,
        hp (by decide), hp (by decide), hp (by decide), hp (by decide),
        hp (by decide), hp (by decide)]; exact hq
  exact hle hx

theorem liftB'_vB {R : Type} [CommRing R] [Algebra K R]
    (v : Fin 4 → R) (p : Fin 4 → Fin 4 → R) (hlin hc012 hc013 hc023 hc123 hq) (i : Fin 4) :
    liftB' K v p hlin hc012 hc013 hc023 hc123 hq (vB K i) = v i :=
  MvPolynomial.aeval_X _ _

theorem liftB'_pB {R : Type} [CommRing R] [Algebra K R]
    (v : Fin 4 → R) (p : Fin 4 → Fin 4 → R) (hlin hc012 hc013 hc023 hc123 hq)
    {i j : Fin 4} (h : i < j) :
    liftB' K v p hlin hc012 hc013 hc023 hc123 hq (pB K i j) = p i j := by
  change (MvPolynomial.aeval _) (pGen K i j) = p i j
  rw [pGen, dite_eq_left h]
  exact MvPolynomial.aeval_X _ _

/-! ## Bigrading `(a, b)` in `(v, p)` and cohomological grading `q = a + 2b` -/

def vDeg (d : GenIdx →₀ ℕ) : ℕ := ∑ i : Fin 4, d (Sum.inl i)
def pDeg (d : GenIdx →₀ ℕ) : ℕ := ∑ e : Edge4, d (Sum.inr e)
def totDeg (d : GenIdx →₀ ℕ) : ℕ := vDeg d + 2 * pDeg d

theorem vDeg_add (d₁ d₂ : GenIdx →₀ ℕ) : vDeg (d₁ + d₂) = vDeg d₁ + vDeg d₂ := by
  simp [vDeg, Finset.sum_add_distrib]

theorem pDeg_add (d₁ d₂ : GenIdx →₀ ℕ) : pDeg (d₁ + d₂) = pDeg d₁ + pDeg d₂ := by
  simp [pDeg, Finset.sum_add_distrib]

theorem totDeg_add (d₁ d₂ : GenIdx →₀ ℕ) : totDeg (d₁ + d₂) = totDeg d₁ + totDeg d₂ := by
  simp [totDeg, vDeg_add, pDeg_add]; ring

private def polyProjBidegFun (a b : ℕ) (f : GenPoly K) : GenPoly K :=
  ∑ d ∈ f.support, if vDeg d = a ∧ pDeg d = b then monomial d (f.coeff d) else 0

private theorem coeff_polyProjBidegFun (a b : ℕ) (f : GenPoly K) (d : GenIdx →₀ ℕ) :
    (polyProjBidegFun K a b f).coeff d = if vDeg d = a ∧ pDeg d = b then f.coeff d else 0 := by
  classical
  change (∑ m ∈ f.support, if vDeg m = a ∧ pDeg m = b then monomial m (f.coeff m) else 0).coeff d = _
  rw [coeff_sum]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · split_ifs <;> simp [coeff_monomial, AddMonoidAlgebra.coeff_zero]
    · intro m _ hmd; split_ifs <;> simp [coeff_monomial, hmd, AddMonoidAlgebra.coeff_zero]
    · intro h'; exact absurd hd h'
  · have hz : f.coeff d = 0 := notMem_support_iff.mp hd
    rw [hz, ite_self]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmd : m ≠ d := fun he => hd (he ▸ hm)
    split_ifs <;> simp [coeff_monomial, hmd, AddMonoidAlgebra.coeff_zero]

def polyProjBideg (a b : ℕ) : GenPoly K →ₗ[K] GenPoly K where
  toFun := polyProjBidegFun K a b
  map_add' f g := by
    ext d
    change (polyProjBidegFun K a b (f + g)).coeff d =
      (polyProjBidegFun K a b f + polyProjBidegFun K a b g).coeff d
    rw [coeff_polyProjBidegFun]
    have h1 : (f + g).coeff d = f.coeff d + g.coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) d
    have h2 : (polyProjBidegFun K a b f + polyProjBidegFun K a b g).coeff d =
        (polyProjBidegFun K a b f).coeff d + (polyProjBidegFun K a b g).coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) d
    rw [h1, h2, coeff_polyProjBidegFun, coeff_polyProjBidegFun]
    split_ifs <;> simp
  map_smul' c f := by
    ext d
    change (polyProjBidegFun K a b (c • f)).coeff d = (c • polyProjBidegFun K a b f).coeff d
    rw [coeff_polyProjBidegFun]
    have h1 : (c • f).coeff d = c * f.coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c f) d
    have h2 : (c • polyProjBidegFun K a b f).coeff d = c * (polyProjBidegFun K a b f).coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c _) d
    rw [h1, h2, coeff_polyProjBidegFun]
    split_ifs <;> simp

theorem coeff_polyProjBideg (a b : ℕ) (f : GenPoly K) (d : GenIdx →₀ ℕ) :
    (polyProjBideg K a b f).coeff d = if vDeg d = a ∧ pDeg d = b then f.coeff d else 0 :=
  coeff_polyProjBidegFun K a b f d

theorem polyProjBideg_monomial (a b : ℕ) (d : GenIdx →₀ ℕ) (c : K) :
    polyProjBideg K a b (monomial d c) =
      if vDeg d = a ∧ pDeg d = b then monomial d c else 0 := by
  ext m
  rw [coeff_polyProjBideg]
  by_cases hdm : d = m
  · subst hdm
    split_ifs <;> simp [coeff_monomial, AddMonoidAlgebra.coeff_zero]
  · split_ifs <;> simp [coeff_monomial, hdm, AddMonoidAlgebra.coeff_zero]

/-- Bihomogeneous polynomials of bidegree `(a, b)` in `(v, p)`. -/
def polyBideg (a b : ℕ) : Submodule K (GenPoly K) :=
  LinearMap.range (polyProjBideg K a b)

theorem mem_polyBideg_iff (a b : ℕ) (f : GenPoly K) :
    f ∈ polyBideg K a b ↔ ∀ d ∈ f.support, vDeg d = a ∧ pDeg d = b := by
  constructor
  · rintro ⟨g, rfl⟩ d hd
    have h := mem_support_iff.mp hd
    rw [coeff_polyProjBideg] at h
    by_contra hne
    rw [ite_eq_right hne] at h
    exact h rfl
  · intro h
    refine ⟨f, ?_⟩
    ext d
    rw [coeff_polyProjBideg]
    by_cases hd : d ∈ f.support
    · rw [ite_eq_left (h d hd)]
    · rw [notMem_support_iff.mp hd, ite_self]

theorem polyBideg_mul {a₁ b₁ a₂ b₂ : ℕ} {f g : GenPoly K}
    (hf : f ∈ polyBideg K a₁ b₁) (hg : g ∈ polyBideg K a₂ b₂) :
    f * g ∈ polyBideg K (a₁ + a₂) (b₁ + b₂) := by
  rw [mem_polyBideg_iff] at hf hg ⊢
  intro d hd
  have hsub := support_mul f g hd
  rcases Finset.mem_add.mp hsub with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  exact ⟨by rw [vDeg_add, (hf d₁ hd₁).1, (hg d₂ hd₂).1],
         by rw [pDeg_add, (hf d₁ hd₁).2, (hg d₂ hd₂).2]⟩

private theorem vGen_mem_polyBideg (i : Fin 4) : vGen K i ∈ polyBideg K 1 0 := by
  rw [vGen, mem_polyBideg_iff]
  intro d hd
  have h1 : d = Finsupp.single (Sum.inl i) 1 := by
    have := mem_support_iff.mp hd
    rw [coeff_X] at this
    by_contra hne
    exact this (ite_eq_right (Ne.symm hne))
  subst h1
  refine ⟨?_, ?_⟩
  · simp only [vDeg, Finsupp.single_apply, Sum.inl.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [pDeg]

private theorem pGen_mem_polyBideg (i j : Fin 4) : pGen K i j ∈ polyBideg K 0 1 := by
  unfold pGen
  split_ifs with h1 h2
  · rw [mem_polyBideg_iff]
    intro d hd
    have he : d = Finsupp.single (Sum.inr ⟨(i, j), h1⟩) 1 := by
      have := mem_support_iff.mp hd
      rw [coeff_X] at this
      by_contra hne
      exact this (ite_eq_right (Ne.symm hne))
    subst he
    refine ⟨by simp [vDeg], ?_⟩
    simp only [pDeg, Finsupp.single_apply, Sum.inr.injEq]
    rw [Finset.sum_eq_single ⟨(i, j), h1⟩]
    · simp
    · intro e _ he'; simp [Ne.symm he']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [mem_polyBideg_iff]
    intro d hd
    have he : d = Finsupp.single (Sum.inr ⟨(j, i), h2⟩) 1 := by
      have := mem_support_iff.mp hd
      rw [coeff_X] at this
      by_contra hne
      exact this (ite_eq_right (Ne.symm hne))
    subst he
    refine ⟨by simp [vDeg], ?_⟩
    simp only [pDeg, Finsupp.single_apply, Sum.inr.injEq]
    rw [Finset.sum_eq_single ⟨(j, i), h2⟩]
    · simp
    · intro e _ he'; simp [Ne.symm he']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · exact Submodule.zero_mem _

private theorem polyProjBideg_monomial_mul (a b : ℕ) (d : GenIdx →₀ ℕ) (c : K) (x : GenPoly K) :
    polyProjBideg K a b (monomial d c * x) =
      if vDeg d ≤ a ∧ pDeg d ≤ b then
        monomial d c * polyProjBideg K (a - vDeg d) (b - pDeg d) x
      else 0 := by
  induction x using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, hf, hg]
    split_ifs
    · rw [map_add, mul_add]
    · rw [add_zero]
  | monomial m r =>
    rw [monomial_mul_monomial, polyProjBideg_monomial, polyProjBideg_monomial]
    by_cases h : vDeg d ≤ a ∧ pDeg d ≤ b
    · rw [ite_eq_left h]
      have hiff : (vDeg (d + m) = a ∧ pDeg (d + m) = b) ↔
          (vDeg m = a - vDeg d ∧ pDeg m = b - pDeg d) := by
        rw [vDeg_add, pDeg_add]; omega
      by_cases hm : vDeg m = a - vDeg d ∧ pDeg m = b - pDeg d
      · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm, monomial_mul_monomial]
      · rw [ite_eq_right (fun h' => hm (hiff.mp h')), ite_eq_right hm, mul_zero]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      rw [vDeg_add, pDeg_add] at h'
      exact h ⟨by omega, by omega⟩

private theorem linRel_mem_polyBideg : linRel K ∈ polyBideg K 0 1 := by
  rw [linRel]
  exact Submodule.add_mem _ (pGen_mem_polyBideg K 0 1) (pGen_mem_polyBideg K 2 3)

private theorem vp_mem_polyBideg (i j l : Fin 4) :
    vGen K i * pGen K j l ∈ polyBideg K 1 1 := by
  simpa only [add_zero, zero_add] using
    polyBideg_mul K (vGen_mem_polyBideg K i) (pGen_mem_polyBideg K j l)

private theorem pp_mem_polyBideg (i j k l : Fin 4) :
    pGen K i j * pGen K k l ∈ polyBideg K 0 2 := by
  simpa only [add_zero] using
    polyBideg_mul K (pGen_mem_polyBideg K i j) (pGen_mem_polyBideg K k l)

private theorem cubRel_mem_polyBideg (i j l : Fin 4) : cubRel K i j l ∈ polyBideg K 1 1 := by
  rw [cubRel]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (vp_mem_polyBideg K i j l) (vp_mem_polyBideg K j i l))
    (vp_mem_polyBideg K l i j)

private theorem quartRel_mem_polyBideg : quartRel K ∈ polyBideg K 0 2 := by
  rw [quartRel]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (pp_mem_polyBideg K 0 1 2 3) (pp_mem_polyBideg K 0 2 1 3))
    (pp_mem_polyBideg K 0 3 1 2)

private theorem polyProjBideg_of_mem_polyBideg {p q : ℕ} {r : GenPoly K}
    (hr : r ∈ polyBideg K p q) (a b : ℕ) :
    polyProjBideg K a b r = if p = a ∧ q = b then r else 0 := by
  by_cases h : p = a ∧ q = b
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    ext d; rw [coeff_polyProjBideg]
    by_cases hd : d ∈ r.support
    · rw [ite_eq_left ((mem_polyBideg_iff K p q r).mp hr d hd)]
    · rw [notMem_support_iff.mp hd, ite_self]
  · rw [ite_eq_right h]
    ext d
    rw [coeff_polyProjBideg, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hd : d ∈ r.support
    · have hdg := (mem_polyBideg_iff K p q r).mp hr d hd
      rw [ite_eq_right (fun hab => h ⟨hdg.1.symm.trans hab.1, hdg.2.symm.trans hab.2⟩)]
    · rw [notMem_support_iff.mp hd, ite_self]

theorem polyProjBideg_mem_presIdeal {f : GenPoly K} (hf : f ∈ presIdeal K) :
    ∀ a b : ℕ, polyProjBideg K a b f ∈ presIdeal K := by
  have hgen : ∀ r ∈ ({linRel K, cubRel K 0 1 2, cubRel K 0 1 3, cubRel K 0 2 3,
      cubRel K 1 2 3, quartRel K} : Set (GenPoly K)),
      ∃ p q : ℕ, r ∈ polyBideg K p q := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, linRel_mem_polyBideg K⟩
    · exact ⟨1, 1, cubRel_mem_polyBideg K 0 1 2⟩
    · exact ⟨1, 1, cubRel_mem_polyBideg K 0 1 3⟩
    · exact ⟨1, 1, cubRel_mem_polyBideg K 0 2 3⟩
    · exact ⟨1, 1, cubRel_mem_polyBideg K 1 2 3⟩
    · exact ⟨0, 2, quartRel_mem_polyBideg K⟩
  refine Submodule.span_induction ?_ (fun _ _ => by rw [map_zero]; exact Ideal.zero_mem _)
    (fun _ _ _ _ hx hy a b => by rw [map_add]; exact Ideal.add_mem _ (hx a b) (hy a b))
    (fun c x _ hx a b => ?_) hf
  · intro r hr a b
    obtain ⟨p, q, hpq⟩ := hgen r hr
    rw [polyProjBideg_of_mem_polyBideg K hpq a b]
    split_ifs
    · exact Ideal.subset_span hr
    · exact Ideal.zero_mem _
  · change polyProjBideg K a b (c * x) ∈ presIdeal K
    rw [c.as_sum, Finset.sum_mul, map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    rw [polyProjBideg_monomial_mul]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx _ _)
    · exact Ideal.zero_mem _

/-- Well-defined projection onto the `(a, b)`-bidegree piece of `B' K`. -/
def bidegProj (a b : ℕ) : B' K →ₗ[K] B' K :=
  Submodule.liftQ (presIdeal K |>.restrictScalars K)
    ((presMk K).toLinearMap.comp (polyProjBideg K a b)) (fun x hx => by
      change presMk K (polyProjBideg K a b x) = 0
      exact presMk_mem_zero K (polyProjBideg_mem_presIdeal K hx a b))

theorem bidegProj_mk (a b : ℕ) (f : GenPoly K) :
    bidegProj K a b (presMk K f) = presMk K (polyProjBideg K a b f) := rfl

/-- The `(a, b)`-bidegree piece of `B' K`. -/
def bidegPiece (a b : ℕ) : Submodule K (B' K) :=
  (polyBideg K a b).map (presMk K).toLinearMap

/-- The cohomological degree-`q` piece of `B' K` (`a + 2b = q`). -/
def degPiece (q : ℕ) : Submodule K (B' K) :=
  ⨆ (a : ℕ) (b : ℕ) (_ : a + 2 * b = q), bidegPiece K a b

/-! ## Canonical graded homomorphisms `B' K →ₐ[K] polyD.H / H / FirstExt` -/

section HomToCohomology
variable [CharP K 2]

def presPolyH : B' K →ₐ[K] (group K).polyD.H :=
  liftB' K (vCls K) (pCls K)
    (by rw [pCls_01_eq_23 K, add_self_alg K])
    (cubic_rel_012 K) (cubic_rel_013 K) (cubic_rel_023 K) (cubic_rel_123 K)
    (quartic_rel K)

theorem presPolyH_vB (i : Fin 4) : presPolyH K (vB K i) = vCls K i :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

theorem presPolyH_pB {i j : Fin 4} (h : i < j) : presPolyH K (pB K i j) = pCls K i j :=
  liftB'_pB K _ _ _ _ _ _ _ _ h

theorem presPolyH_pB_all (i j : Fin 4) : presPolyH K (pB K i j) = pCls K i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact presPolyH_pB K hlt
  · rw [pB_diag, pCls_diag, map_zero]
  · rw [pB_symm, pCls_symm]; exact presPolyH_pB K hgt

def presH : B' K →ₐ[K] (group K).H :=
  (group K).comparison.symm.toAlgHom.comp (presPolyH K)

def presExt : B' K →ₐ[K] (group K).FirstExt :=
  (group K).barExt.toAlgHom.comp (presH K)

theorem presH_vB (i : Fin 4) : presH K (vB K i) = vH K i := by
  rw [presH, AlgHom.comp_apply, presPolyH_vB]; rfl

theorem presH_pB (i j : Fin 4) : presH K (pB K i j) = pH K i j := by
  rw [presH, AlgHom.comp_apply, presPolyH_pB_all]; rfl

theorem presExt_vB (i : Fin 4) : presExt K (vB K i) = vExt K i := by
  rw [presExt, AlgHom.comp_apply, presH_vB]; rfl

theorem presExt_pB (i j : Fin 4) : presExt K (pB K i j) = pExt K i j := by
  rw [presExt, AlgHom.comp_apply, presH_pB]; rfl

end HomToCohomology

/-! ## Cyclic mod-5 pentagon presentation `Pent K` -/

/-- The 4-variable polynomial ring `K[s₀, s₁=s₃, s₂, s₄]`. -/
abbrev SPoly := MvPolynomial (Fin 4) K

def sidePoly : ZMod 5 → SPoly K
  | ⟨0, _⟩ => X 0
  | ⟨1, _⟩ => X 1
  | ⟨2, _⟩ => X 2
  | ⟨3, _⟩ => X 1
  | ⟨4, _⟩ => X 3

/-- The 5-variable polynomial ring over `SPoly K` in the pentagon diagonals `b₀, …, b₄`. -/
abbrev PentPoly := MvPolynomial (ZMod 5) (SPoly K)

def pentRel (i : ZMod 5) : PentPoly K :=
  X i * X (i + 1) - (C (sidePoly K (i - 1) * sidePoly K (i + 1)) + C (sidePoly K i) * X (i + 3))

def pentIdeal : Ideal (PentPoly K) := Ideal.span (Set.range (pentRel K))

/-- The cyclic mod-5 pentagon presentation algebra `Pent K`. -/
abbrev Pent := PentPoly K ⧸ pentIdeal K

abbrev pentMk : PentPoly K →ₐ[SPoly K] Pent K := Ideal.Quotient.mkₐ (SPoly K) (pentIdeal K)

def bP (i : ZMod 5) : Pent K := pentMk K (X i)
def sP (i : ZMod 5) : Pent K := algebraMap (SPoly K) (Pent K) (sidePoly K i)

theorem pent_rel (i : ZMod 5) :
    bP K i * bP K (i + 1) = sP K (i - 1) * sP K (i + 1) + sP K i * bP K (i + 3) := by
  have h : pentMk K (pentRel K i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [pentRel, map_sub, map_mul, map_add, map_mul, map_mul, map_mul] at h
  exact sub_eq_zero.mp h

section PentIso
variable [CharP K 2]

private theorem add_self_pent (x : Pent K) : x + x = 0 := by
  have h2 : (2 : Pent K) = 0 := by
    rw [← map_ofNat (algebraMap K (Pent K)) 2, CharTwo.two_eq_zero, map_zero]
  have h : (2 : Pent K) * x = 0 := by rw [h2, zero_mul]
  rwa [two_mul] at h

def toPent : B' K →ₐ[K] Pent K :=
  liftB' K
    (fun i => match i with | 0 => sP K 0 | 1 => bP K 1 | 2 => bP K 4 | 3 => sP K 4)
    (fun i j =>
      match i, j with
      | 0, 1 => sP K 1 | 1, 0 => sP K 1
      | 0, 2 => bP K 2 | 2, 0 => bP K 2
      | 0, 3 => bP K 0 | 3, 0 => bP K 0
      | 1, 2 => sP K 2 | 2, 1 => sP K 2
      | 1, 3 => bP K 3 | 3, 1 => bP K 3
      | 2, 3 => sP K 3 | 3, 2 => sP K 3
      | _, _ => 0)
    (by change sP K 1 + sP K 3 = 0; have h13 : sP K 3 = sP K 1 := rfl; rw [h13, add_self_pent K])
    (by
      have h := pent_rel K 1
      change bP K 1 * bP K 2 = sP K 0 * sP K 2 + sP K 1 * bP K 4 at h
      change sP K 0 * sP K 2 + bP K 1 * bP K 2 + bP K 4 * sP K 1 = 0
      rw [h]; have hcalc :
        sP K 0 * sP K 2 + (sP K 0 * sP K 2 + sP K 1 * bP K 4) + bP K 4 * sP K 1 =
          (sP K 0 * sP K 2 + sP K 1 * bP K 4) + (sP K 0 * sP K 2 + sP K 1 * bP K 4) := by ring
      rw [hcalc, add_self_pent K])
    (by
      have h := pent_rel K 0
      change bP K 0 * bP K 1 = sP K 4 * sP K 1 + sP K 0 * bP K 3 at h
      change sP K 0 * bP K 3 + bP K 1 * bP K 0 + sP K 4 * sP K 1 = 0
      rw [mul_comm (bP K 1) (bP K 0), h]
      have hcalc :
        sP K 0 * bP K 3 + (sP K 4 * sP K 1 + sP K 0 * bP K 3) + sP K 4 * sP K 1 =
          (sP K 0 * bP K 3 + sP K 4 * sP K 1) + (sP K 0 * bP K 3 + sP K 4 * sP K 1) := by ring
      rw [hcalc, add_self_pent K])
    (by
      have h := pent_rel K 4
      change bP K 4 * bP K 0 = sP K 3 * sP K 0 + sP K 4 * bP K 2 at h
      change sP K 0 * sP K 3 + bP K 4 * bP K 0 + sP K 4 * bP K 2 = 0
      rw [h]
      have hcalc :
        sP K 0 * sP K 3 + (sP K 3 * sP K 0 + sP K 4 * bP K 2) + sP K 4 * bP K 2 =
          (sP K 0 * sP K 3 + sP K 4 * bP K 2) + (sP K 0 * sP K 3 + sP K 4 * bP K 2) := by ring
      rw [hcalc, add_self_pent K])
    (by
      have h := pent_rel K 3
      change bP K 3 * bP K 4 = sP K 2 * sP K 4 + sP K 3 * bP K 1 at h
      change bP K 1 * sP K 3 + bP K 4 * bP K 3 + sP K 4 * sP K 2 = 0
      rw [mul_comm (bP K 4) (bP K 3), h]
      have hcalc :
        bP K 1 * sP K 3 + (sP K 2 * sP K 4 + sP K 3 * bP K 1) + sP K 4 * sP K 2 =
          (bP K 1 * sP K 3 + sP K 2 * sP K 4) + (bP K 1 * sP K 3 + sP K 2 * sP K 4) := by ring
      rw [hcalc, add_self_pent K])
    (by
      have h := pent_rel K 2
      change bP K 2 * bP K 3 = sP K 1 * sP K 3 + sP K 2 * bP K 0 at h
      change sP K 1 * sP K 3 + bP K 2 * bP K 3 + bP K 0 * sP K 2 = 0
      rw [h]
      have hcalc :
        sP K 1 * sP K 3 + (sP K 1 * sP K 3 + sP K 2 * bP K 0) + bP K 0 * sP K 2 =
          (sP K 1 * sP K 3 + sP K 2 * bP K 0) + (sP K 1 * sP K 3 + sP K 2 * bP K 0) := by ring
      rw [hcalc, add_self_pent K])

def sPolyToB' : SPoly K →ₐ[K] B' K :=
  MvPolynomial.aeval fun i : Fin 4 =>
    match i with
    | 0 => vB K 0
    | 1 => pB K 0 1
    | 2 => pB K 1 2
    | 3 => vB K 3

def ofPent : Pent K →ₐ[K] B' K := by
  let bVal : ZMod 5 → B' K
    | ⟨0, _⟩ => pB K 0 3
    | ⟨1, _⟩ => vB K 1
    | ⟨2, _⟩ => pB K 0 2
    | ⟨3, _⟩ => pB K 1 3
    | ⟨4, _⟩ => vB K 2
  let g : PentPoly K →+* B' K := MvPolynomial.eval₂Hom (sPolyToB' K).toRingHom bVal
  have hg_comm (c : K) : g (algebraMap K (PentPoly K) c) = algebraMap K (B' K) c := by
    change g (C (algebraMap K (SPoly K) c)) = _
    rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  let gAlg : PentPoly K →ₐ[K] B' K := { g with commutes' := hg_comm }
  have hker : pentIdeal K ≤ RingHom.ker gAlg.toRingHom := by
    rw [pentIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change gAlg (pentRel K i) = 0
    rw [pentRel, map_sub, map_mul, map_add, map_mul, map_mul, map_mul]
    have hc (s : SPoly K) : gAlg (C s) = sPolyToB' K s := MvPolynomial.eval₂Hom_C _ _ _
    have hx (j : ZMod 5) : gAlg (X j) = bVal j := MvPolynomial.eval₂Hom_X' _ _ _
    rw [hc, hc, hc, hx, hx, hx, sub_eq_add_alg K]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      match i with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
      | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · change pB K 0 3 * vB K 1 + (sPolyToB' K (X 3) * sPolyToB' K (X 1) +
        sPolyToB' K (X 0) * pB K 1 3) = 0
      simp only [sPolyToB', MvPolynomial.aeval_X]
      rw [← B'_cubic_013 K]; ring
    · change vB K 1 * pB K 0 2 + (sPolyToB' K (X 0) * sPolyToB' K (X 2) +
        sPolyToB' K (X 1) * vB K 2) = 0
      simp only [sPolyToB', MvPolynomial.aeval_X]
      rw [← B'_cubic_012 K]; ring
    · change pB K 0 2 * pB K 1 3 + (sPolyToB' K (X 1) * sPolyToB' K (X 1) +
        sPolyToB' K (X 2) * pB K 0 3) = 0
      simp only [sPolyToB', MvPolynomial.aeval_X]
      rw [← B'_quartic K, pB_01_eq_23 K]; ring
    · change pB K 1 3 * vB K 2 + (sPolyToB' K (X 2) * sPolyToB' K (X 3) +
        sPolyToB' K (X 1) * vB K 1) = 0
      simp only [sPolyToB', MvPolynomial.aeval_X]
      rw [← B'_cubic_123 K, pB_01_eq_23 K]; ring
    · change vB K 2 * pB K 0 3 + (sPolyToB' K (X 1) * sPolyToB' K (X 0) +
        sPolyToB' K (X 3) * pB K 0 2) = 0
      simp only [sPolyToB', MvPolynomial.aeval_X]
      rw [← B'_cubic_023 K, pB_01_eq_23 K]; ring
  exact Ideal.Quotient.liftₐ (pentIdeal K) gAlg (fun _ hx => hker hx)

private theorem toPent_vB_0 : toPent K (vB K 0) = sP K 0 := liftB'_vB K _ _ _ _ _ _ _ _ 0
private theorem toPent_vB_1 : toPent K (vB K 1) = bP K 1 := liftB'_vB K _ _ _ _ _ _ _ _ 1
private theorem toPent_vB_2 : toPent K (vB K 2) = bP K 4 := liftB'_vB K _ _ _ _ _ _ _ _ 2
private theorem toPent_vB_3 : toPent K (vB K 3) = sP K 4 := liftB'_vB K _ _ _ _ _ _ _ _ 3
private theorem toPent_pB_01 : toPent K (pB K 0 1) = sP K 1 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)
private theorem toPent_pB_02 : toPent K (pB K 0 2) = bP K 2 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)
private theorem toPent_pB_03 : toPent K (pB K 0 3) = bP K 0 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)
private theorem toPent_pB_12 : toPent K (pB K 1 2) = sP K 2 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)
private theorem toPent_pB_13 : toPent K (pB K 1 3) = bP K 3 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)
private theorem toPent_pB_23 : toPent K (pB K 2 3) = sP K 3 := liftB'_pB K _ _ _ _ _ _ _ _ (by decide)

private theorem ofPent_C (s : SPoly K) :
    ofPent K (algebraMap (SPoly K) (Pent K) s) = sPolyToB' K s :=
  MvPolynomial.eval₂Hom_C _ _ s

private theorem ofPent_bP_0 : ofPent K (bP K 0) = pB K 0 3 := MvPolynomial.eval₂Hom_X' _ _ 0
private theorem ofPent_bP_1 : ofPent K (bP K 1) = vB K 1 := MvPolynomial.eval₂Hom_X' _ _ 1
private theorem ofPent_bP_2 : ofPent K (bP K 2) = pB K 0 2 := MvPolynomial.eval₂Hom_X' _ _ 2
private theorem ofPent_bP_3 : ofPent K (bP K 3) = pB K 1 3 := MvPolynomial.eval₂Hom_X' _ _ 3
private theorem ofPent_bP_4 : ofPent K (bP K 4) = vB K 2 := MvPolynomial.eval₂Hom_X' _ _ 4

def pentEquiv : B' K ≃ₐ[K] Pent K :=
  AlgEquiv.ofAlgHom (toPent K) (ofPent K)
    (by
      apply Ideal.Quotient.algHom_ext K
      apply AlgHom.toRingHom_injective
      apply MvPolynomial.ringHom_ext
      · intro s
        change toPent K (ofPent K (algebraMap (SPoly K) (Pent K) s)) = algebraMap (SPoly K) (Pent K) s
        induction s using MvPolynomial.induction_on with
        | C c =>
          change toPent K (ofPent K (algebraMap K (Pent K) c)) = algebraMap K (Pent K) c
          rw [AlgHom.commutes, AlgHom.commutes]
        | add p q hp hq =>
          rw [map_add, map_add, map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, map_mul, map_mul, hp]
          congr 1
          rw [ofPent_C]
          fin_cases j
          · rw [sPolyToB', MvPolynomial.aeval_X]; exact toPent_vB_0 K
          · rw [sPolyToB', MvPolynomial.aeval_X]; exact toPent_pB_01 K
          · rw [sPolyToB', MvPolynomial.aeval_X]; exact toPent_pB_12 K
          · rw [sPolyToB', MvPolynomial.aeval_X]; exact toPent_vB_3 K
      · intro i
        change toPent K (ofPent K (bP K i)) = bP K i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
          match i with
          | ⟨0, _⟩ => exact Or.inl rfl
          | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
          | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
          | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · rw [ofPent_bP_0, toPent_pB_03]
        · rw [ofPent_bP_1, toPent_vB_1]
        · rw [ofPent_bP_2, toPent_pB_02]
        · rw [ofPent_bP_3, toPent_pB_13]
        · rw [ofPent_bP_4, toPent_vB_2])
    (by
      apply B'_hom_ext K
      · intro i
        fin_cases i
        · change ofPent K (toPent K (vB K 0)) = vB K 0
          rw [toPent_vB_0, sP, ofPent_C]; exact MvPolynomial.aeval_X _ 0
        · change ofPent K (toPent K (vB K 1)) = vB K 1
          rw [toPent_vB_1, ofPent_bP_1]
        · change ofPent K (toPent K (vB K 2)) = vB K 2
          rw [toPent_vB_2, ofPent_bP_4]
        · change ofPent K (toPent K (vB K 3)) = vB K 3
          rw [toPent_vB_3, sP, ofPent_C]; exact MvPolynomial.aeval_X _ 3
      · intro i j hij
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        · change ofPent K (toPent K (pB K 0 1)) = pB K 0 1
          rw [toPent_pB_01, sP, ofPent_C]; exact MvPolynomial.aeval_X _ 1
        · change ofPent K (toPent K (pB K 0 2)) = pB K 0 2
          rw [toPent_pB_02, ofPent_bP_2]
        · change ofPent K (toPent K (pB K 0 3)) = pB K 0 3
          rw [toPent_pB_03, ofPent_bP_0]
        · change ofPent K (toPent K (pB K 1 2)) = pB K 1 2
          rw [toPent_pB_12, sP, ofPent_C]; exact MvPolynomial.aeval_X _ 2
        · change ofPent K (toPent K (pB K 1 3)) = pB K 1 3
          rw [toPent_pB_13, ofPent_bP_3]
        · change ofPent K (toPent K (pB K 2 3)) = pB K 2 3
          rw [toPent_pB_23, sP, ofPent_C]
          exact (MvPolynomial.aeval_X _ 1).trans (pB_01_eq_23 K))

end PentIso

end
end CharTwo.Sp4
