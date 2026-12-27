import CharTwo.ExampleGL2Lie
import CharTwo.SymbolPGLBasis
import CharTwo.SymbolPGLCycles
import CharTwo.LocalDoubling
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# The reduced restricted nullcone N_{GL₂}

Proves that the reduced restricted nullcone of `GL₂` consists of matrices with
equal diagonal entries `h₁ = h₂ = h` satisfying `h² = u v`, identifies
`(GL2.group K).Cone ≃ₐ[K] (SL2.group K).Cone` via `(toSL K).pullN`, identifies
`(GL2.group K).Cone ≃ₐ[K] PGL2.E K`, and proves `(GL2.group K).Cone` is a
normal integral domain over every characteristic-two field `K`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

abbrev D := (group K).polyD
abbrev N := (group K).Cone
abbrev res := (D K).restrict

theorem equations :
    (D K).equations =
      Ideal.span {h₁ K ^ 2 + u K * v K, w K * u K, w K * v K, h₂ K ^ 2 + u K * v K} := by
  apply le_antisymm
  · let I := Ideal.span {h₁ K ^ 2 + u K * v K, w K * u K, w K * v K, h₂ K ^ 2 + u K * v K}
    apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := (cotangent K).surjective x
    change (D K).d (tangentMap K p) ∈ I
    induction p using MvPolynomial.induction_on with
    | C r => rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]; exact I.zero_mem
    | add p q hp hq => rw [map_add, map_add]; exact I.add_mem hp hq
    | mul_X p i hp =>
      have hi : (D K).d (tangentMap K (X i)) ∈ I := by
        fin_cases i
        · change (D K).d (tangentMap K (X 0)) ∈ I
          rw [tangentMap_h₁, d_h₁]; exact Ideal.subset_span (by simp)
        · change (D K).d (tangentMap K (X 1)) ∈ I
          rw [tangentMap_u, d_u]; exact Ideal.subset_span (by simp)
        · change (D K).d (tangentMap K (X 2)) ∈ I
          rw [tangentMap_v, d_v]; exact Ideal.subset_span (by simp)
        · change (D K).d (tangentMap K (X 3)) ∈ I
          rw [tangentMap_h₂, d_h₂]; exact Ideal.subset_span (by simp)
      rw [map_mul, Differential.product]
      exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hp)
  · apply Ideal.span_le.mpr
    rintro z (rfl | rfl | rfl | h)
    · exact Ideal.subset_span ⟨h₁ K, d_h₁ K⟩
    · exact Ideal.subset_span ⟨u K, d_u K⟩
    · exact Ideal.subset_span ⟨v K, d_v K⟩
    · rw [Set.mem_singleton_iff.mp h]; exact Ideal.subset_span ⟨h₂ K, d_h₂ K⟩

theorem res_w : res K (w K) = 0 := by
  let := (D K).cone_reduced
  apply IsNilpotent.eq_zero
  exact ⟨2, by rw [← map_pow, ← d_w]; exact (D K).restrict_boundary (w K)⟩

theorem res_h₂ : res K (h₂ K) = res K (h₁ K) := by
  have h : res K (h₁ K) + res K (h₂ K) = 0 := by rw [← map_add]; exact res_w K
  calc
    res K (h₂ K) = res K (h₁ K) + (res K (h₁ K) + res K (h₂ K)) := by
      rw [← add_assoc, twice K, zero_add]
    _ = res K (h₁ K) := by rw [h, add_zero]

theorem square_on_cone : res K (u K) * res K (v K) = res K (h₁ K) ^ 2 := by
  have he := (D K).restrict_boundary (h₁ K)
  rw [d_h₁, map_add, map_pow, map_mul] at he
  exact add_left_cancel (he.trans (twice K _).symm)

/-! ### Isomorphism `(GL2.group K).Cone ≃ₐ[K] (SL2.group K).Cone` -/

private def liftFromSLQ : (SL2.group K).Q →ₐ[K] N K :=
  (aeval ![res K (h₁ K), res K (u K), res K (v K)]).comp (SL2.cotangent K).symm.toAlgHom

private theorem liftFromSLQ_h : liftFromSLQ K (SL2.h K) = res K (h₁ K) := by
  have h : (SL2.cotangent K).symm (SL2.h K) = X 0 :=
    (SL2.cotangent K).symm_apply_eq.mpr (SL2.tangentMap_h K).symm
  change aeval ![res K (h₁ K), res K (u K), res K (v K)] ((SL2.cotangent K).symm (SL2.h K)) = _
  rw [h, aeval_X]; rfl

private theorem liftFromSLQ_u : liftFromSLQ K (SL2.u K) = res K (u K) := by
  have h : (SL2.cotangent K).symm (SL2.u K) = X 1 :=
    (SL2.cotangent K).symm_apply_eq.mpr (SL2.tangentMap_u K).symm
  change aeval ![res K (h₁ K), res K (u K), res K (v K)] ((SL2.cotangent K).symm (SL2.u K)) = _
  rw [h, aeval_X]; rfl

private theorem liftFromSLQ_v : liftFromSLQ K (SL2.v K) = res K (v K) := by
  have h : (SL2.cotangent K).symm (SL2.v K) = X 2 :=
    (SL2.cotangent K).symm_apply_eq.mpr (SL2.tangentMap_v K).symm
  change aeval ![res K (h₁ K), res K (u K), res K (v K)] ((SL2.cotangent K).symm (SL2.v K)) = _
  rw [h, aeval_X]; rfl

def coneFromSL : (SL2.group K).Cone →ₐ[K] N K :=
  Ideal.Quotient.liftₐ _ (liftFromSLQ K) (by
    let := (D K).cone_reduced
    apply radical_le_ker _ _ inferInstance
    rw [SL2.equations, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change liftFromSLQ K (SL2.h K ^ 2 + SL2.u K * SL2.v K) = 0
    rw [map_add, map_pow, map_mul, liftFromSLQ_h, liftFromSLQ_u, liftFromSLQ_v, square_on_cone,
      twice K])

theorem coneFromSL_restrict (x : (SL2.group K).Q) :
    coneFromSL K ((SL2.group K).polyD.restrict x) = liftFromSLQ K x := rfl

def coneToSL : N K ≃ₐ[K] (SL2.group K).Cone :=
  AlgEquiv.ofAlgHom (toSL K).pullN (coneFromSL K) (by
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := (SL2.group K).polyD.restrict_surjective z
    have hcomp : ((toSL K).pullN.comp (liftFromSLQ K)) = (SL2.group K).polyD.restrict := by
      apply SL2.jet_ext K
      · rw [AlgHom.comp_apply, liftFromSLQ_h]
        change (SL2.group K).polyD.restrict ((toSL K).pullQ (h₁ K)) = _
        rw [toSL_pullQ_h₁]
      · rw [AlgHom.comp_apply, liftFromSLQ_u]
        change (SL2.group K).polyD.restrict ((toSL K).pullQ (u K)) = _
        rw [toSL_pullQ_u]
      · rw [AlgHom.comp_apply, liftFromSLQ_v]
        change (SL2.group K).polyD.restrict ((toSL K).pullQ (v K)) = _
        rw [toSL_pullQ_v]
    exact DFunLike.congr_fun hcomp x) (by
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := (D K).restrict_surjective z
    have hcomp : ((coneFromSL K).comp ((toSL K).pullN.comp (res K))) = res K := by
      apply jet_ext K
      · change coneFromSL K ((SL2.group K).polyD.restrict ((toSL K).pullQ (h₁ K))) = _
        rw [toSL_pullQ_h₁, coneFromSL_restrict, liftFromSLQ_h]
      · change coneFromSL K ((SL2.group K).polyD.restrict ((toSL K).pullQ (u K))) = _
        rw [toSL_pullQ_u, coneFromSL_restrict, liftFromSLQ_u]
      · change coneFromSL K ((SL2.group K).polyD.restrict ((toSL K).pullQ (v K))) = _
        rw [toSL_pullQ_v, coneFromSL_restrict, liftFromSLQ_v]
      · change coneFromSL K ((SL2.group K).polyD.restrict ((toSL K).pullQ (h₂ K))) = _
        rw [toSL_pullQ_h₂, coneFromSL_restrict, liftFromSLQ_h, res_h₂]
    exact DFunLike.congr_fun hcomp x)

theorem coneToSL_apply (x : N K) : coneToSL K x = (toSL K).pullN x := rfl

/-! ### Explicit identification `N_{GL₂} ≃ₐ[K] K[x², xy, y²]`, radical, and normality -/

abbrev Plane := MvPolynomial (Fin 2) K

private def quadEvalQ : (group K).Q →ₐ[K] Plane K :=
  atMatrix K ![X 0 * X 1, X 0 ^ 2, X 1 ^ 2, X 0 * X 1]

private theorem quadEvalQ_h₁ : quadEvalQ K (h₁ K) = X 0 * X 1 := atMatrix_h₁ K _
private theorem quadEvalQ_u : quadEvalQ K (u K) = X 0 ^ 2 := atMatrix_u K _
private theorem quadEvalQ_v : quadEvalQ K (v K) = X 1 ^ 2 := atMatrix_v K _
private theorem quadEvalQ_h₂ : quadEvalQ K (h₂ K) = X 0 * X 1 := atMatrix_h₂ K _

def coneToPlane : N K →ₐ[K] Plane K :=
  Ideal.Quotient.liftₐ _ (quadEvalQ K) (by
    apply radical_le_ker _ _ inferInstance
    rw [equations, Ideal.span_le]
    rintro z (rfl | rfl | rfl | h)
    · change quadEvalQ K (h₁ K ^ 2 + u K * v K) = 0
      rw [map_add, map_pow, map_mul, quadEvalQ_h₁, quadEvalQ_u, quadEvalQ_v, mul_pow, twice K]
    · change quadEvalQ K ((h₁ K + h₂ K) * u K) = 0
      rw [map_mul, map_add, quadEvalQ_h₁, quadEvalQ_h₂, twice K, zero_mul]
    · change quadEvalQ K ((h₁ K + h₂ K) * v K) = 0
      rw [map_mul, map_add, quadEvalQ_h₁, quadEvalQ_h₂, twice K, zero_mul]
    · rw [Set.mem_singleton_iff.mp h]
      change quadEvalQ K (h₂ K ^ 2 + u K * v K) = 0
      rw [map_add, map_pow, map_mul, quadEvalQ_h₂, quadEvalQ_u, quadEvalQ_v, mul_pow, twice K])

theorem coneToPlane_res (x : (group K).Q) : coneToPlane K (res K x) = quadEvalQ K x := rfl

omit [CharP K 2] in
private theorem double_mem_PSq (p : Plane K) : Local.Pairs.double (Fin 2) K p ∈ PGL2.PSq K := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [Local.Pairs.double_C, C_eq_algebraMap]
    exact (PGL2.PSq K).algebraMap_mem r
  | add p q hp hq => rw [map_add]; exact (PGL2.PSq K).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, Local.Pairs.double_X]
    exact (PGL2.PSq K).mul_mem hp (sq_mem K (X i))

private theorem pair_zero_of_quad_zero {p q : Plane K}
    (h : Local.Pairs.double (Fin 2) K p + (X 0 * X 1) * Local.Pairs.double (Fin 2) K q = 0) :
    p = 0 ∧ q = 0 := by
  let a : PGL2.PSq K := ⟨Local.Pairs.double (Fin 2) K p, double_mem_PSq K p⟩
  let b : PGL2.PSq K := ⟨Local.Pairs.double (Fin 2) K q, double_mem_PSq K q⟩
  have he : PGL2.embedSquares K a + PGL2.embedSquares K b * PGL2.mixed K =
      PGL2.embedSquares K 0 + PGL2.embedSquares K 0 * PGL2.mixed K := by
    apply Subtype.ext
    change Local.Pairs.double (Fin 2) K p + Local.Pairs.double (Fin 2) K q * (X 0 * X 1) =
      0 + 0 * (X 0 * X 1)
    rw [mul_comm (Local.Pairs.double (Fin 2) K q), h, zero_mul, add_zero]
  obtain ⟨ha, hb⟩ := PGL2.unique_form K a b 0 0 he
  have hp0 : Local.Pairs.double (Fin 2) K p = Local.Pairs.double (Fin 2) K 0 :=
    (congrArg Subtype.val ha).trans (map_zero _).symm
  have hq0 : Local.Pairs.double (Fin 2) K q = Local.Pairs.double (Fin 2) K 0 :=
    (congrArg Subtype.val hb).trans (map_zero _).symm
  exact ⟨Local.Pairs.double_injective hp0, Local.Pairs.double_injective hq0⟩

private theorem reduce_mod_cone (x : (group K).Q) :
    ∃ p q : Plane K,
      x - (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) ∈
        Ideal.span {h₁ K + h₂ K, h₁ K ^ 2 + u K * v K} := by
  let I : Ideal (group K).Q := Ideal.span {h₁ K + h₂ K, h₁ K ^ 2 + u K * v K}
  have hwI : h₁ K + h₂ K ∈ I := Ideal.subset_span (by simp)
  have hqI : h₁ K ^ 2 + u K * v K ∈ I := Ideal.subset_span (by simp)
  obtain ⟨f, rfl⟩ := (cotangent K).surjective x
  change ∃ p q : Plane K, tangentMap K f - (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) ∈ I
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r, 0, ?_⟩
    rw [map_zero, mul_zero, add_zero, C_eq_algebraMap, C_eq_algebraMap, AlgHom.commutes,
      AlgHom.commutes, sub_self]
    exact I.zero_mem
  | add f g hf hg =>
    obtain ⟨p₁, q₁, h₁I⟩ := hf
    obtain ⟨p₂, q₂, h₂I⟩ := hg
    refine ⟨p₁ + p₂, q₁ + q₂, ?_⟩
    have heq : tangentMap K (f + g) - (aeval ![u K, v K] (p₁ + p₂) +
        h₁ K * aeval ![u K, v K] (q₁ + q₂)) =
        (tangentMap K f - (aeval ![u K, v K] p₁ + h₁ K * aeval ![u K, v K] q₁)) +
        (tangentMap K g - (aeval ![u K, v K] p₂ + h₁ K * aeval ![u K, v K] q₂)) := by
      rw [map_add, map_add, map_add]; ring
    rw [heq]
    exact I.add_mem h₁I h₂I
  | mul_X f i hf =>
    obtain ⟨p, q, hI⟩ := hf
    have hmulI : tangentMap K (f * X i) -
        (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X i) ∈ I := by
      rw [map_mul, ← sub_mul]
      exact I.mul_mem_right _ hI
    have hstep {p' q' : Plane K}
        (hrem : (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X i) -
          (aeval ![u K, v K] p' + h₁ K * aeval ![u K, v K] q') ∈ I) :
        tangentMap K (f * X i) - (aeval ![u K, v K] p' + h₁ K * aeval ![u K, v K] q') ∈ I := by
      have := I.add_mem hmulI hrem
      simpa only [sub_add_sub_cancel] using this
    fin_cases i
    · refine ⟨q * (X 0 * X 1), p, hstep ?_⟩
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X 0) -
        (aeval ![u K, v K] (q * (X 0 * X 1)) + h₁ K * aeval ![u K, v K] p) ∈ I
      rw [tangentMap_h₁, map_mul, map_mul, aeval_X, aeval_X]
      have hrel : (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * h₁ K -
          (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) =
          aeval ![u K, v K] q * (h₁ K ^ 2 + u K * v K) := by
        rw [sub_eq_iff_eq_add]
        calc
          (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * h₁ K
              = aeval ![u K, v K] q * (h₁ K ^ 2 + u K * v K) +
                (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) -
                aeval ![u K, v K] q * (u K * v K + u K * v K) := by ring
          _ = aeval ![u K, v K] q * (h₁ K ^ 2 + u K * v K) +
                (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) := by
            rw [twice K, mul_zero, sub_zero]
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * h₁ K -
        (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) ∈ I
      rw [hrel]
      exact I.mul_mem_left _ hqI
    · refine ⟨p * X 0, q * X 0, hstep ?_⟩
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X 1) -
        (aeval ![u K, v K] (p * X 0) + h₁ K * aeval ![u K, v K] (q * X 0)) ∈ I
      rw [tangentMap_u, map_mul, map_mul, aeval_X]
      have : (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * u K -
          (aeval ![u K, v K] p * u K + h₁ K * (aeval ![u K, v K] q * u K)) = 0 := by ring
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * u K -
        (aeval ![u K, v K] p * u K + h₁ K * (aeval ![u K, v K] q * u K)) ∈ I
      rw [this]; exact I.zero_mem
    · refine ⟨p * X 1, q * X 1, hstep ?_⟩
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X 2) -
        (aeval ![u K, v K] (p * X 1) + h₁ K * aeval ![u K, v K] (q * X 1)) ∈ I
      rw [tangentMap_v, map_mul, map_mul, aeval_X]
      have : (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * v K -
          (aeval ![u K, v K] p * v K + h₁ K * (aeval ![u K, v K] q * v K)) = 0 := by ring
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * v K -
        (aeval ![u K, v K] p * v K + h₁ K * (aeval ![u K, v K] q * v K)) ∈ I
      rw [this]; exact I.zero_mem
    · refine ⟨q * (X 0 * X 1), p, hstep ?_⟩
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * tangentMap K (X 3) -
        (aeval ![u K, v K] (q * (X 0 * X 1)) + h₁ K * aeval ![u K, v K] p) ∈ I
      rw [tangentMap_h₂, map_mul, map_mul, aeval_X, aeval_X]
      have h21 : h₂ K = h₁ K + (h₁ K + h₂ K) := by
        rw [← add_assoc, twice K, zero_add]
      have hrel : (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * h₂ K -
          (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) =
          (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * (h₁ K + h₂ K) +
            aeval ![u K, v K] q * (h₁ K ^ 2 + u K * v K) := by
        conv_lhs => rw [h21]
        rw [sub_eq_iff_eq_add]
        calc
          (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * (h₁ K + (h₁ K + h₂ K))
              = (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * (h₁ K + h₂ K) +
                aeval ![u K, v K] q * (h₁ K ^ 2 + u K * v K) +
                (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) -
                aeval ![u K, v K] q * (u K * v K + u K * v K) := by ring
          _ = _ := by rw [twice K, mul_zero, sub_zero]
      change (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) * h₂ K -
        (aeval ![u K, v K] q * (u K * v K) + h₁ K * aeval ![u K, v K] p) ∈ I
      rw [hrel]
      exact I.add_mem (I.mul_mem_left _ hwI) (I.mul_mem_left _ hqI)

private theorem quadEvalQ_comp_uv :
    (quadEvalQ K).comp (aeval ![u K, v K]) = Local.Pairs.double (Fin 2) K := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, Local.Pairs.double_X]
  fin_cases i
  · simp [quadEvalQ_u]
  · simp [quadEvalQ_v]

theorem radical :
    (D K).equations.radical = Ideal.span {h₁ K + h₂ K, h₁ K ^ 2 + u K * v K} := by
  let I : Ideal (group K).Q := Ideal.span {h₁ K + h₂ K, h₁ K ^ 2 + u K * v K}
  have hle : I ≤ (D K).equations.radical := by
    apply Ideal.span_le.mpr
    rintro z (rfl | h)
    · exact (D K).restrict_eq_zero.mp (res_w K)
    · rw [Set.mem_singleton_iff.mp h]
      exact Ideal.le_radical (Ideal.subset_span ⟨h₁ K, d_h₁ K⟩)
  refine le_antisymm ?_ hle
  intro x hx
  obtain ⟨p, q, hI⟩ := reduce_mod_cone K x
  have hzero : coneToPlane K (res K x) = 0 := by
    rw [(D K).restrict_eq_zero.mpr hx, map_zero]
  have hI0 : res K (x - (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q)) = 0 :=
    (D K).restrict_eq_zero.mpr (hle hI)
  rw [map_sub, sub_eq_zero] at hI0
  rw [hI0, coneToPlane_res, map_add, map_mul, quadEvalQ_h₁] at hzero
  change ((quadEvalQ K).comp (aeval ![u K, v K])) p +
      X 0 * X 1 * ((quadEvalQ K).comp (aeval ![u K, v K])) q = 0 at hzero
  rw [quadEvalQ_comp_uv] at hzero
  obtain ⟨rfl, rfl⟩ := pair_zero_of_quad_zero K hzero
  simpa only [map_zero, mul_zero, add_zero, sub_zero] using hI

theorem coneToPlane_injective : Function.Injective (coneToPlane K) := by
  intro z₁ z₂ h
  apply sub_eq_zero.mp
  obtain ⟨x, hx⟩ := (D K).restrict_surjective (z₁ - z₂)
  rw [← hx]
  have hxmem : x ∈ (D K).equations.radical := by
    rw [radical]
    obtain ⟨p, q, hI⟩ := reduce_mod_cone K x
    have hz0 : coneToPlane K (res K x) = 0 := by rw [hx, map_sub, h, sub_self]
    have hI0 : res K (x - (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q)) = 0 := by
      apply (D K).restrict_eq_zero.mpr
      show x - (aeval ![u K, v K] p + h₁ K * aeval ![u K, v K] q) ∈ (D K).equations.radical
      rw [radical]; exact hI
    rw [map_sub, sub_eq_zero] at hI0
    rw [hI0, coneToPlane_res, map_add, map_mul, quadEvalQ_h₁] at hz0
    change ((quadEvalQ K).comp (aeval ![u K, v K])) p +
        X 0 * X 1 * ((quadEvalQ K).comp (aeval ![u K, v K])) q = 0 at hz0
    rw [quadEvalQ_comp_uv] at hz0
    obtain ⟨rfl, rfl⟩ := pair_zero_of_quad_zero K hz0
    simpa only [map_zero, mul_zero, add_zero, sub_zero] using hI
  exact (D K).restrict_eq_zero.mpr hxmem

theorem coneToPlane_mem (z : N K) : coneToPlane K z ∈ PGL2.E K := by
  obtain ⟨x, rfl⟩ := (D K).restrict_surjective z
  obtain ⟨f, rfl⟩ := (cotangent K).surjective x
  change quadEvalQ K (tangentMap K f) ∈ PGL2.E K
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]; exact (PGL2.E K).algebraMap_mem r
  | add f g hf hg => rw [map_add, map_add]; exact (PGL2.E K).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul]
    refine (PGL2.E K).mul_mem hf ?_
    fin_cases i
    · change quadEvalQ K (tangentMap K (X 0)) ∈ PGL2.E K
      rw [tangentMap_h₁, quadEvalQ_h₁]; exact PGL2.UV K
    · change quadEvalQ K (tangentMap K (X 1)) ∈ PGL2.E K
      rw [tangentMap_u, quadEvalQ_u]; exact PGL2.UU K
    · change quadEvalQ K (tangentMap K (X 2)) ∈ PGL2.E K
      rw [tangentMap_v, quadEvalQ_v]; exact PGL2.VV K
    · change quadEvalQ K (tangentMap K (X 3)) ∈ PGL2.E K
      rw [tangentMap_h₂, quadEvalQ_h₂]; exact PGL2.UV K

def coneEquivEven : N K ≃ₐ[K] PGL2.E K :=
  AlgEquiv.ofBijective ((coneToPlane K).codRestrict (PGL2.E K) (coneToPlane_mem K)) (by
    constructor
    · exact fun _ _ h => coneToPlane_injective K (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      have hsurj : ∀ y : Plane K, y ∈ PGL2.E K → ∃ z : N K, coneToPlane K z = y := by
        intro y hy
        change y ∈ Algebra.adjoin K _ at hy
        induction hy using Algebra.adjoin_induction with
        | mem q hq =>
          rcases hq with rfl | rfl | hq
          · exact ⟨res K (u K), quadEvalQ_u K⟩
          · exact ⟨res K (h₁ K), quadEvalQ_h₁ K⟩
          · rw [Set.mem_singleton_iff.mp hq]
            exact ⟨res K (v K), quadEvalQ_v K⟩
        | algebraMap r => exact ⟨algebraMap K (N K) r, AlgHom.commutes _ r⟩
        | add a b _ _ ha hb =>
          obtain ⟨z₁, hz₁⟩ := ha
          obtain ⟨z₂, hz₂⟩ := hb
          exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
        | mul a b _ _ ha hb =>
          obtain ⟨z₁, hz₁⟩ := ha
          obtain ⟨z₂, hz₂⟩ := hb
          exact ⟨z₁ * z₂, by rw [map_mul, hz₁, hz₂]⟩
      obtain ⟨z, hz⟩ := hsurj p hp
      exact ⟨z, Subtype.ext hz⟩)

theorem cone_domain : IsDomain (N K) :=
  Function.Injective.isDomain (coneToPlane K).toRingHom (coneToPlane_injective K)

omit [CharP K 2] in
private theorem homogeneousComponent_mul_eq (a b : Plane K) (n : ℕ) :
    homogeneousComponent n (a * b) =
      ∑ i ∈ Finset.range (a.totalDegree + 1),
        ∑ j ∈ Finset.range (b.totalDegree + 1),
          if n = i + j then homogeneousComponent i a * homogeneousComponent j b else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent a, ← sum_homogeneousComponent b, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : (homogeneousComponent i a * homogeneousComponent j b).IsHomogeneous (i + j) :=
    (homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)
  rw [homogeneousComponent_of_mem hij]

omit [CharP K 2] in
private theorem even_hom_components {p : Plane K} (hp : p ∈ PGL2.E K) (n : ℕ) (hn : Odd n) :
    homogeneousComponent n p = 0 := by
  change p ∈ Algebra.adjoin K _ at hp
  induction hp using Algebra.adjoin_induction generalizing n with
  | mem y hy =>
    rcases hy with rfl | rfl | hy
    · have h2 : (PGL2.U K ^ 2 : Plane K).IsHomogeneous 2 :=
        (isHomogeneous_X K (0 : Fin 2)).pow 2
      rw [homogeneousComponent_of_mem h2, ite_eq_right (by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hn)]
    · have h2 : (PGL2.U K * PGL2.V K : Plane K).IsHomogeneous 2 :=
        (isHomogeneous_X K (0 : Fin 2)).mul (isHomogeneous_X K (1 : Fin 2))
      rw [homogeneousComponent_of_mem h2, ite_eq_right (by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hn)]
    · rw [Set.mem_singleton_iff.mp hy]
      have h2 : (PGL2.V K ^ 2 : Plane K).IsHomogeneous 2 :=
        (isHomogeneous_X K (1 : Fin 2)).pow 2
      rw [homogeneousComponent_of_mem h2, ite_eq_right (by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hn)]
  | algebraMap r =>
    have h0 : (algebraMap K (Plane K) r).IsHomogeneous 0 := by
      rw [← C_eq_algebraMap]; exact isHomogeneous_C _ r
    rw [homogeneousComponent_of_mem h0, ite_eq_right (by rintro rfl; exact (Nat.not_odd_iff_even.mpr Even.zero) hn)]
  | add a b _ _ ha hb => rw [map_add, ha n hn, hb n hn, add_zero]
  | mul a b _ _ ha hb =>
    rw [homogeneousComponent_mul_eq]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    next hsum =>
      rcases Nat.even_or_odd i with he1 | ho1
      · have ho2 : Odd j := by
          obtain ⟨k, hk⟩ := he1
          obtain ⟨m, hm⟩ := hn
          exact ⟨m - k, by omega⟩
        rw [hb j ho2, mul_zero]
      · rw [ha i ho1, zero_mul]
    next => rfl

/-- `K[u², uv, v²]` is integrally closed inside `K[u, v]`, hence `N_{GL₂}` is normal
over every characteristic-two field `K`. -/
theorem even_integrallyClosed : IsIntegrallyClosed (PGL2.E K) := by
  let incl : PGL2.E K →+* Plane K := (PGL2.E K).val.toRingHom
  have hinj : Function.Injective incl := Subtype.coe_injective
  let f : FractionRing (PGL2.E K) →+* FractionRing (Plane K) :=
    IsFractionRing.lift (g := (algebraMap (Plane K) (FractionRing (Plane K))).comp incl)
      ((IsFractionRing.injective (Plane K) (FractionRing (Plane K))).comp hinj)
  have hf_inj : Function.Injective f := f.injective
  have hf_comm (a : PGL2.E K) : f (algebraMap (PGL2.E K) _ a) =
      algebraMap (Plane K) _ (incl a) :=
    IsFractionRing.lift_algebraMap _ _
  rw [isIntegrallyClosed_iff (FractionRing (PGL2.E K))]
  intro z hz
  have hz' : IsIntegral (Plane K) (f z) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    refine ⟨p.map incl, hp_monic.map incl, ?_⟩
    have hcomp : Polynomial.eval₂ (algebraMap (Plane K) (FractionRing (Plane K))) (f z)
        (p.map incl) = f (Polynomial.eval₂ (algebraMap (PGL2.E K) (FractionRing (PGL2.E K))) z p) := by
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      ext a
      exact (hf_comm a).symm
    rw [hcomp, hp_eval, map_zero]
  obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff (FractionRing (Plane K))).mp inferInstance hz'
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PGL2.E K) z
  have hmul : incl b * w = incl a := by
    apply IsFractionRing.injective (Plane K) (FractionRing (Plane K))
    rw [map_mul, hw, ← hf_comm, ← map_mul]
    have hbne : algebraMap (PGL2.E K) (FractionRing (PGL2.E K)) b ≠ 0 :=
      mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero hb)
    rw [mul_div_cancel₀ _ hbne, hf_comm]
  let we := ∑ n ∈ (Finset.range (w.totalDegree + 1)).filter Even, homogeneousComponent n w
  let wo := ∑ n ∈ (Finset.range (w.totalDegree + 1)).filter Odd, homogeneousComponent n w
  have hw_split : we + wo = w := by
    have hdisj : Disjoint ((Finset.range (w.totalDegree + 1)).filter Even)
        ((Finset.range (w.totalDegree + 1)).filter Odd) :=
      Finset.disjoint_filter.mpr fun _ _ he ho => (Nat.not_odd_iff_even.mpr he) ho
    rw [← Finset.sum_union hdisj]
    have hunion : (Finset.range (w.totalDegree + 1)).filter Even ∪
        (Finset.range (w.totalDegree + 1)).filter Odd = Finset.range (w.totalDegree + 1) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.elim And.left And.left, fun h => by
        rcases Nat.even_or_odd n with he | ho
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, ho⟩⟩
    rw [hunion]
    exact sum_homogeneousComponent w
  have hwe_mem : we ∈ PGL2.E K := by
    refine (PGL2.E K).sum_mem fun n hn => ?_
    rw [Finset.mem_filter] at hn
    exact (PGL2.homogeneous_mem_iff K (homogeneousComponent_isHomogeneous n w)).mpr
      (Or.inl hn.2)
  have hwo_even (n : ℕ) (hn : Even n) : homogeneousComponent n wo = 0 := by
    rw [show wo = ∑ k ∈ (Finset.range (w.totalDegree + 1)).filter Odd,
      homogeneousComponent k w from rfl, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous k w)]
    exact ite_eq_right fun (h : n = k) => (Nat.not_odd_iff_even.mpr (h ▸ hn)) hk.2
  have hwo_zero : wo = 0 := by
    have hodd : incl b * wo = incl a - incl b * we := by
      rw [← hmul, ← hw_split, mul_add]; ring
    have heven_mem : incl a - incl b * we ∈ PGL2.E K :=
      (PGL2.E K).sub_mem a.property ((PGL2.E K).mul_mem b.property hwe_mem)
    have hprod0 : incl b * wo = 0 := by
      rw [← sum_homogeneousComponent (incl b * wo)]
      refine Finset.sum_eq_zero fun n _ => ?_
      rcases Nat.even_or_odd n with he | ho
      · rw [homogeneousComponent_mul_eq]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split
        next hsum =>
          rcases Nat.even_or_odd i with he1 | ho1
          · have he2 : Even j := by
              obtain ⟨k, hk⟩ := he1
              obtain ⟨m, hm⟩ := he
              exact ⟨m - k, by omega⟩
            rw [hwo_even j he2, mul_zero]
          · rw [even_hom_components K (show incl b ∈ PGL2.E K from b.property) i ho1, zero_mul]
        next => rfl
      · rw [hodd]
        exact even_hom_components K heven_mem n ho
    have hb_ne : incl b ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero incl).symm))
    exact (mul_eq_zero.mp hprod0).resolve_left hb_ne
  have hw_mem : w ∈ PGL2.E K := by
    rw [← hw_split, hwo_zero, add_zero]
    exact hwe_mem
  refine ⟨⟨w, hw_mem⟩, hf_inj ?_⟩
  rw [hf_comm]
  exact hw

theorem cone_normal : IsIntegrallyClosed (N K) := by
  let := cone_domain K
  let := even_integrallyClosed K
  exact IsIntegrallyClosed.of_equiv (coneEquivEven K).symm.toRingEquiv

end
end CharTwo.GL2
