import CharTwo.ExampleCoupledSL2Cohomology
import CharTwo.ExampleCoupledReductive
import CharTwo.SymbolPGLOrder

/-!
# Inversion Tate algebra and first-kernel cohomology of PGL₂ × PGL₂

We identify `T_{PGL₂ × PGL₂}`, `GrT_{PGL₂ × PGL₂}`, `FirstExt_{PGL₂ × PGL₂}`,
and `H_{PGL₂ × PGL₂}` with `Adj4 K = K[u₁², u₁v₁, v₁², u₂², u₂v₂, v₂²]`,
prove vanishing in odd degrees and `dim_K (H_{PGL₂ × PGL₂})_2 = 6`, and record
naturality along `SL₂ × SL₂ → PGL₂ × PGL₂`. We also provide the generic
graded-ring reconstruction `subalgebraGraded` reused for `G`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup MvPolynomial Symbol Local Algebra.TensorProduct

variable (K : Type) [Field K]

theorem homogeneousComponent_mem_Even4 (n : ℕ) {p : P4 K} (hp : p ∈ Even4 K) :
    homogeneousComponent n p ∈ Even4 K := by
  rw [mem_Even4_iff] at hp ⊢
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  have hne : p.coeff m ≠ 0 := by
    split at hm
    · exact hm
    · exact absurd rfl hm
  exact hp m (mem_support_iff.mpr hne)

theorem homogeneousComponent_mem_Adj4 (n : ℕ) {p : P4 K} (hp : p ∈ Adj4 K) :
    homogeneousComponent n p ∈ Adj4 K := by
  rw [mem_Adj4_iff] at hp ⊢
  intro m hm
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  have hne : p.coeff m ≠ 0 := by
    split at hm
    · exact hm
    · exact absurd rfl hm
  exact hp m (mem_support_iff.mpr hne)

section SubalgebraGraded

variable {K}
variable {B : Type} [CommRing B] [Algebra K B] (H : AffineGroup K B)
  (S : Subalgebra K (P4 K))
  (hcomp : ∀ (n : ℕ) {p : P4 K}, p ∈ S → homogeneousComponent n p ∈ S)
  (eT : H.T ≃ₐ[K] S)
  (hord : ∀ n z, z ∈ H.F n ↔ (eT z).val ∈ O4 K ^ n)

def subalgebraParts : OnPieces H.F S where
  val n x _ := ⟨homogeneousComponent n (eT x).val, hcomp n (eT x).prop⟩
  add _ a b _ _ := Subtype.ext (by
    change homogeneousComponent _ (eT (a + b)).val = _
    rw [map_add, Subalgebra.coe_add, map_add]; rfl)
  kill _ x _ h := Subtype.ext (high_component ((hord _ x).mp h))

def subalgebraRead : H.GrT →ₐ[K] S where
  toRingHom := ringOfTerms (subalgebraParts H S hcomp eT hord).lift (by
    apply Subtype.ext
    rw [← term_one H.F (mem_zero _ _), OnPieces.lift_term]
    change homogeneousComponent 0 (eT 1).val = 1
    rw [map_one]
    exact hom_component_self (isHomogeneous_one _ _)) (by
    intro n m x y hx hy
    apply Subtype.ext
    rw [term_mul, OnPieces.lift_term, OnPieces.lift_term, OnPieces.lift_term]
    change homogeneousComponent (n + m) (eT (x * y)).val = _
    rw [map_mul, Subalgebra.coe_mul]
    exact leading_mul ((hord _ x).mp hx) ((hord _ y).mp hy))
  commutes' c := by
    apply Subtype.ext
    change ((subalgebraParts H S hcomp eT hord).lift (algebraMap K H.GrT c)).val = _
    rw [gr_algebraMap, OnPieces.lift_term]
    change homogeneousComponent 0 (eT (algebraMap K H.T c)).val = (algebraMap K S c).val
    rw [AlgEquiv.commutes]
    change homogeneousComponent 0 (algebraMap K (P4 K) c) = algebraMap K (P4 K) c
    rw [← C_eq_algebraMap]
    exact hom_component_self (isHomogeneous_C _ _)

theorem subalgebraRead_term {n : ℕ} {x : H.T} (hx : x ∈ H.F n) :
    subalgebraRead H S hcomp eT hord (term H.F n x hx) =
      ⟨homogeneousComponent n (eT x).val, hcomp n (eT x).prop⟩ :=
  (subalgebraParts H S hcomp eT hord).lift_term _ _ hx

theorem subalgebraRead_proj (q : ℕ) (x : H.GrT) :
    (subalgebraRead H S hcomp eT hord (proj H.F q x)).val =
      homogeneousComponent q (subalgebraRead H S hcomp eT hord x).val := by
  induction x using gr_induction H.F with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, Subalgebra.coe_add, hx, hy, map_add, Subalgebra.coe_add, map_add]
  | hom n x hx =>
    rw [proj_term, subalgebraRead_term, hom_component (component_hom _ _)]
    split
    · exact congrArg Subtype.val (subalgebraRead_term H S hcomp eT hord hx)
    · rw [map_zero]; rfl

theorem subalgebraRead_injective : Function.Injective (subalgebraRead H S hcomp eT hord) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r, rfl⟩ := grMk_surjective _ x
  apply (grMk_eq_zero_iff _ _).mpr
  intro n
  have e := subalgebraRead_proj H S hcomp eT hord n (grMk _ r)
  rw [proj_grMk, subalgebraRead_term, hx, Subalgebra.coe_zero, map_zero] at e
  change homogeneousComponent n (eT (r.val.coeff n)).val = 0 at e
  have h := remainder ((hord n (r.val.coeff n)).mp (coeff_mem _ r n))
  change (eT (r.val.coeff n)).val - homogeneousComponent n (eT (r.val.coeff n)).val ∈ O4 K ^ (n + 1) at h
  rw [e, sub_zero] at h
  exact (hord (n + 1) (r.val.coeff n)).mpr h

theorem subalgebraRead_homogeneous {n : ℕ} {p : S} (hp : p.val.IsHomogeneous n) :
    subalgebraRead H S hcomp eT hord
      (term H.F n (eT.symm p) ((hord n _).mpr (by
        rw [AlgEquiv.apply_symm_apply]; exact homogeneous_origin hp))) = p := by
  apply Subtype.ext
  rw [subalgebraRead_term]
  change homogeneousComponent n (eT (eT.symm p)).val = p.val
  rw [AlgEquiv.apply_symm_apply, hom_component_self hp]

theorem subalgebraRead_surjective : Function.Surjective (subalgebraRead H S hcomp eT hord) := by
  intro p
  change p ∈ (subalgebraRead H S hcomp eT hord).range
  have hsum : p = ∑ i ∈ Finset.range (p.val.totalDegree + 1),
      (⟨homogeneousComponent i p.val, hcomp i p.prop⟩ : S) := by
    apply Subtype.ext
    change p.val = S.val _
    rw [map_sum]
    exact (sum_homogeneousComponent p.val).symm
  rw [hsum]
  exact sum_mem fun i _ => ⟨_, subalgebraRead_homogeneous H S hcomp eT hord (component_hom i p.val)⟩

/-- Associated graded algebra reconstructed from `H.T ≃ₐ[K] S` and the exact filtration order. -/
def subalgebraGraded : H.GrT ≃ₐ[K] S :=
  AlgEquiv.ofBijective (subalgebraRead H S hcomp eT hord)
    ⟨subalgebraRead_injective H S hcomp eT hord, subalgebraRead_surjective H S hcomp eT hord⟩

theorem subalgebraGraded_term {n : ℕ} {x : H.T} (hx : x ∈ H.F n) :
    (subalgebraGraded H S hcomp eT hord (term H.F n x hx)).val =
      homogeneousComponent n (eT x).val :=
  congrArg Subtype.val (subalgebraRead_term H S hcomp eT hord hx)

theorem subalgebraGraded_degree (n : ℕ) (z : H.GrT) :
    z ∈ grade K H.F n ↔ (subalgebraGraded H S hcomp eT hord z).val.IsHomogeneous n := by
  rw [mem_grade]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [subalgebraGraded_term]
    exact component_hom _ _
  · intro hp
    refine ⟨eT.symm (subalgebraGraded H S hcomp eT hord z),
      (hord n _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact homogeneous_origin hp), ?_⟩
    apply (subalgebraGraded H S hcomp eT hord).injective
    exact subalgebraRead_homogeneous H S hcomp eT hord hp

theorem subalgebraGraded_pullGrT [CharP K 2] (f : (S2 K).Hom H)
    (hpull : ∀ z : H.T, f.pullT z = tateS2 K (eT z).val) (z : H.GrT) :
    f.pullGrT z = gradedS2 K (subalgebraGraded H S hcomp eT hord z).val := by
  induction z using gr_induction H.F with
  | zero => rw [map_zero, map_zero, Subalgebra.coe_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, Subalgebra.coe_add, map_add, hx, hy]
  | hom n x hx =>
    apply readS2_injective K
    rw [f.pullGrT_term, readS2_term, hpull, AlgEquiv.symm_apply_apply,
      readS2_gradedS2, subalgebraGraded_term]

end SubalgebraGraded

private theorem pair_mem_E (a b : ℕ) (hab : Even (a + b)) :
    (X 0 : SL2.P K) ^ a * X 1 ^ b ∈ PGL2.E K := by
  obtain ⟨k, hk⟩ := hab
  induction k generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [ha, hb, pow_zero, pow_zero, mul_one]; exact (PGL2.E K).one_mem
  | succ k ih =>
    by_cases ha2 : 2 ≤ a
    · have h := ih (a - 2) b (by omega)
      have heq : (X 0 : SL2.P K) ^ a * X 1 ^ b =
          ((X 0 : SL2.P K) ^ (a - 2) * X 1 ^ b) * (PGL2.U K ^ 2) := by
        have : a = (a - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        simp only [PGL2.U]; ring
      rw [heq]; exact (PGL2.E K).mul_mem h (PGL2.UU K)
    · by_cases hb2 : 2 ≤ b
      · have h := ih a (b - 2) (by omega)
        have heq : (X 0 : SL2.P K) ^ a * X 1 ^ b =
            ((X 0 : SL2.P K) ^ a * X 1 ^ (b - 2)) * (PGL2.V K ^ 2) := by
          have : b = (b - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          simp only [PGL2.V]; ring
        rw [heq]; exact (PGL2.E K).mul_mem h (PGL2.VV K)
      · have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        rw [ha1, hb1, pow_one, pow_one]; exact PGL2.UV K

/-- Identification `PGL2.E K ⊗[K] PGL2.E K ≃ₐ[K] Adj4 K`. -/
def adjPolyEquiv : PGL2.E K ⊗[K] PGL2.E K ≃ₐ[K] Adj4 K := by
  let f : PGL2.E K ⊗[K] PGL2.E K →ₐ[K] P4 K :=
    (polyTensorEquiv K).toAlgHom.comp
      (Algebra.TensorProduct.map (PGL2.E K).val (PGL2.E K).val)
  have hmem (t : PGL2.E K ⊗[K] PGL2.E K) : f t ∈ Adj4 K := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact (Adj4 K).add_mem hx hy
    | tmul a b =>
      change polyTensorEquiv K (a.val ⊗ₜ[K] b.val) ∈ Adj4 K
      rw [polyTensorEquiv_tmul]
      have h1 : PGL2.E K ≤ (Adj4 K).comap (MvPolynomial.aeval ![u1 K, v1 K]) := by
        apply Algebra.adjoin_le
        rintro _ (rfl | rfl | h)
        · change MvPolynomial.aeval ![u1 K, v1 K] (PGL2.U K ^ 2) ∈ Adj4 K
          rw [map_pow, aeval_X]; exact Algebra.subset_adjoin (by simp)
        · change MvPolynomial.aeval ![u1 K, v1 K] (PGL2.U K * PGL2.V K) ∈ Adj4 K
          rw [map_mul, aeval_X, aeval_X]; exact Algebra.subset_adjoin (by simp)
        · rw [Set.mem_singleton_iff.mp h]
          change MvPolynomial.aeval ![u1 K, v1 K] (PGL2.V K ^ 2) ∈ Adj4 K
          rw [map_pow, aeval_X]; exact Algebra.subset_adjoin (by simp)
      have h2 : PGL2.E K ≤ (Adj4 K).comap (MvPolynomial.aeval ![u2 K, v2 K]) := by
        apply Algebra.adjoin_le
        rintro _ (rfl | rfl | h)
        · change MvPolynomial.aeval ![u2 K, v2 K] (PGL2.U K ^ 2) ∈ Adj4 K
          rw [map_pow, aeval_X]; exact Algebra.subset_adjoin (by simp)
        · change MvPolynomial.aeval ![u2 K, v2 K] (PGL2.U K * PGL2.V K) ∈ Adj4 K
          rw [map_mul, aeval_X, aeval_X]; exact Algebra.subset_adjoin (by simp)
        · rw [Set.mem_singleton_iff.mp h]
          change MvPolynomial.aeval ![u2 K, v2 K] (PGL2.V K ^ 2) ∈ Adj4 K
          rw [map_pow, aeval_X]; exact Algebra.subset_adjoin (by simp)
      exact (Adj4 K).mul_mem (h1 a.prop) (h2 b.prop)
  refine AlgEquiv.ofBijective (f.codRestrict (Adj4 K) hmem) ⟨?_, ?_⟩
  · intro x y he
    have h' : f x = f y := congrArg Subtype.val he
    exact PGL2.tensor_injective Subtype.val_injective Subtype.val_injective
      ((polyTensorEquiv K).injective h')
  · rintro ⟨p, hp⟩
    have htmul (a b : PGL2.E K) :
        f.toRingHom (a ⊗ₜ[K] b) = polyTensorEquiv K (a.val ⊗ₜ[K] b.val) := by
      change f (a ⊗ₜ[K] b) = _
      simp only [f, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]; rfl
    have hle : Adj4 K ≤ f.range := by
      apply Algebra.adjoin_le
      rintro z (rfl | rfl | rfl | rfl | rfl | h)
      · refine ⟨⟨PGL2.U K ^ 2, PGL2.UU K⟩ ⊗ₜ[K] 1, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, mul_one, map_pow, aeval_X]; rfl
      · refine ⟨⟨PGL2.U K * PGL2.V K, PGL2.UV K⟩ ⊗ₜ[K] 1, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, mul_one, map_mul, aeval_X,
          aeval_X]; rfl
      · refine ⟨⟨PGL2.V K ^ 2, PGL2.VV K⟩ ⊗ₜ[K] 1, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, mul_one, map_pow, aeval_X]; rfl
      · refine ⟨1 ⊗ₜ[K] ⟨PGL2.U K ^ 2, PGL2.UU K⟩, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, one_mul, map_pow, aeval_X]; rfl
      · refine ⟨1 ⊗ₜ[K] ⟨PGL2.U K * PGL2.V K, PGL2.UV K⟩, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, one_mul, map_mul, aeval_X,
          aeval_X]; rfl
      · rw [Set.mem_singleton_iff.mp h]
        refine ⟨1 ⊗ₜ[K] ⟨PGL2.V K ^ 2, PGL2.VV K⟩, ?_⟩
        rw [htmul, polyTensorEquiv_tmul, Subalgebra.coe_one, map_one, one_mul, map_pow, aeval_X]; rfl
    obtain ⟨t, ht⟩ := hle hp
    exact ⟨t, Subtype.ext ht⟩

theorem adjPolyEquiv_tmul (a b : PGL2.E K) :
    (adjPolyEquiv K (a ⊗ₜ[K] b)).val = polyTensorEquiv K (a.val ⊗ₜ[K] b.val) := rfl

variable [CharP K 2]

/-- Inversion Tate algebra of `PGL₂ × PGL₂` as `Adj4 K = K[u₁², u₁v₁, v₁², u₂², u₂v₂, v₂²]`. -/
def tateAdj : (Adj K).T ≃ₐ[K] Adj4 K :=
  (kunneth (PGL2.group K) (PGL2.group K)).symm.trans
    ((Algebra.TensorProduct.congr (PGL2.tate K) (PGL2.tate K)).trans (adjPolyEquiv K))

theorem tateAdj_kunneth (a b : (PGL2.group K).T) :
    (tateAdj K (kunneth (PGL2.group K) (PGL2.group K) (a ⊗ₜ[K] b))).val =
      polyTensorEquiv K ((PGL2.tate K a).val ⊗ₜ[K] (PGL2.tate K b).val) := by
  rw [tateAdj, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

theorem adjProj_pullT (z : (Adj K).T) :
    (adjProj K).pullT z = tateS2 K (tateAdj K z).val := by
  have ht (t : (PGL2.group K).T ⊗[K] (PGL2.group K).T) :
      (adjProj K).pullT (kunneth (PGL2.group K) (PGL2.group K) t) =
        tateS2 K (tateAdj K (kunneth (PGL2.group K) (PGL2.group K) t)).val := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, Subalgebra.coe_add, map_add, hx, hy]
    | tmul a b =>
      rw [adjProj, kunneth_natural, Algebra.TensorProduct.map_tmul, PGL2.pullT, PGL2.pullT,
        tateAdj_kunneth, tateS2, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_apply_apply]
      rfl
  simpa only [AlgEquiv.apply_symm_apply] using
    ht ((kunneth (PGL2.group K) (PGL2.group K)).symm z)

theorem orderAdj (n : ℕ) (z : (Adj K).T) :
    z ∈ (Adj K).F n ↔ (tateAdj K z).val ∈ O4 K ^ n := by
  constructor
  · intro hz
    have h := (adjProj K).pullT_mem hz
    rw [adjProj_pullT] at h
    exact (tateS2_order K n _).mp h
  · intro hp
    have hback : ∀ p : Adj4 K, p.val ∈ O4 K ^ n → (tateAdj K).symm p ∈ (Adj K).F n := by
      intro p hp
      have hmon (m : Fin 4 →₀ ℕ) (hm : m ∈ p.val.support) :
          monomial m (p.val.coeff m) ∈ Adj4 K := by
        rw [mem_Adj4_iff]
        intro m' hm'
        rw [mem_support_iff, coeff_monomial] at hm'
        have heq : m = m' := by by_contra h; exact hm' (ite_eq_right h)
        exact heq ▸ (mem_Adj4_iff K _).mp p.prop m hm
      have hsum : p = ∑ m ∈ p.val.support.attach,
          (⟨monomial m.val (p.val.coeff m.val), hmon m.val m.prop⟩ : Adj4 K) := by
        apply Subtype.ext
        change p.val = (Adj4 K).val _
        rw [map_sum]
        exact (Finset.sum_attach p.val.support (fun m => monomial m (p.val.coeff m))).symm ▸
          p.val.as_sum
      rw [hsum, map_sum]
      refine Ideal.sum_mem _ fun m _ => ?_
      have hm : m.val ∈ p.val.support := m.prop
      have hdeg : n ≤ Finsupp.degree m.val := mem_origin_pow.mp hp m.val hm
      have ⟨h1, h2⟩ := (mem_Adj4_iff K _).mp p.prop m.val hm
      let p₁ : PGL2.E K := ⟨(X 0 : SL2.P K) ^ m.val 0 * X 1 ^ m.val 1,
        pair_mem_E K (m.val 0) (m.val 1) h1⟩
      let p₂ : PGL2.E K := ⟨(X 0 : SL2.P K) ^ m.val 2 * X 1 ^ m.val 3,
        pair_mem_E K (m.val 2) (m.val 3) h2⟩
      have hp₁ : p₁.val ∈ SL2.O K ^ (m.val 0 + m.val 1) :=
        homogeneous_origin (by simpa only [one_mul] using
          ((isHomogeneous_X K 0).pow (m.val 0)).mul ((isHomogeneous_X K 1).pow (m.val 1)))
      have hp₂ : p₂.val ∈ SL2.O K ^ (m.val 2 + m.val 3) :=
        homogeneous_origin (by simpa only [one_mul] using
          ((isHomogeneous_X K 0).pow (m.val 2)).mul ((isHomogeneous_X K 1).pow (m.val 3)))
      have ht₁ : (PGL2.tate K).symm p₁ ∈ (PGL2.group K).F (m.val 0 + m.val 1) :=
        (PGL2.order K (m.val 0 + m.val 1) _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact hp₁)
      have ht₂ : (PGL2.tate K).symm p₂ ∈ (PGL2.group K).F (m.val 2 + m.val 3) :=
        (PGL2.order K (m.val 2 + m.val 3) _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact hp₂)
      have hprod :
          (tateAdj K).symm ⟨monomial m.val (p.val.coeff m.val), hmon m.val m.prop⟩ =
            algebraMap K (Adj K).T (p.val.coeff m.val) *
              ((fstHom (PGL2.group K) (PGL2.group K)).pullT ((PGL2.tate K).symm p₁) *
               (sndHom (PGL2.group K) (PGL2.group K)).pullT ((PGL2.tate K).symm p₂)) := by
        apply (tateAdj K).injective
        apply Subtype.ext
        rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes, ← kunneth_tmul,
          Subalgebra.coe_mul, tateAdj_kunneth, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply, polyTensorEquiv_tmul]
        change monomial m.val (p.val.coeff m.val) =
          algebraMap K (P4 K) (p.val.coeff m.val) *
            (MvPolynomial.aeval ![u1 K, v1 K] ((X 0 : SL2.P K) ^ m.val 0 * X 1 ^ m.val 1) *
             MvPolynomial.aeval ![u2 K, v2 K] ((X 0 : SL2.P K) ^ m.val 2 * X 1 ^ m.val 3))
        rw [← C_eq_algebraMap, map_mul, map_pow, map_pow, aeval_X, aeval_X,
          map_mul, map_pow, map_pow, aeval_X, aeval_X, monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, u1, v1, u2, v2]
        ring
      rw [hprod]
      apply Ideal.mul_mem_left
      have hd : Finsupp.degree m.val = (m.val 0 + m.val 1) + (m.val 2 + m.val 3) := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ m.val.support)
            (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_four]
        ring
      have hmul := Filtration.mul (W := (Adj K).F) (m.val 0 + m.val 1) (m.val 2 + m.val 3)
        (Ideal.mul_mem_mul
          ((fstHom (PGL2.group K) (PGL2.group K)).pullT_mem ht₁)
          ((sndHom (PGL2.group K) (PGL2.group K)).pullT_mem ht₂))
      exact Filtration.down (W := (Adj K).F) (hd ▸ hdeg) hmul
    simpa only [AlgEquiv.symm_apply_apply] using hback (tateAdj K z) hp

/-- Associated graded Tate algebra of `PGL₂ × PGL₂` as `Adj4 K`. -/
def gradedAdj : (Adj K).GrT ≃ₐ[K] Adj4 K :=
  subalgebraGraded (Adj K) (Adj4 K) (homogeneousComponent_mem_Adj4 K) (tateAdj K) (orderAdj K)

theorem gradedAdj_degree (n : ℕ) (z : (Adj K).GrT) :
    z ∈ grade K (Adj K).F n ↔ (gradedAdj K z).val.IsHomogeneous n :=
  subalgebraGraded_degree (Adj K) (Adj4 K) (homogeneousComponent_mem_Adj4 K)
    (tateAdj K) (orderAdj K) n z

theorem adjProj_pullGrT (z : (Adj K).GrT) :
    (adjProj K).pullGrT z = gradedS2 K (gradedAdj K z).val :=
  subalgebraGraded_pullGrT (Adj K) (Adj4 K) (homogeneousComponent_mem_Adj4 K)
    (tateAdj K) (orderAdj K) (adjProj K) (adjProj_pullT K) z

theorem symbol_symm_degree {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {H : AffineGroup K B} (hH : H.Reductive)
    (n : ℕ) (z : H.FirstExt) :
    z ∈ H.FirstExtq n ↔ hH.maps.symbol.symm z ∈ grade K H.F n := by
  have h1 := (hH.evaluation_and_symbols.properties hH.maps).symbol_graded n
    (hH.maps.symbol.symm z)
  rwa [AlgEquiv.apply_symm_apply] at h1

theorem pullExt_via_symbol {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (hG : G.Reductive) (hH : H.Reductive) (f : G.Hom H) (z : H.FirstExt) :
    f.pullExt z = hG.maps.symbol (f.pullGrT (hH.maps.symbol.symm z)) := by
  have hnat := derivedNatural hG hH f hG.maps hH.maps
  have h1 := hnat.symbol (hH.maps.symbol.symm z)
  rw [AlgEquiv.apply_symm_apply] at h1
  exact h1.symm

theorem pullH_via_barExt {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)
    (z : H.H) (y : G.FirstExt) (hy : f.pullExt (H.barExt z) = y) :
    f.pullH z = G.barExt.symm y := by
  apply G.barExt.injective
  rw [AlgEquiv.apply_symm_apply, ← f.pullExt_barExt, hy]

theorem cup_no_odd_of_ext {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {H : AffineGroup K B} {n : ℕ}
    (h : H.FirstExtq n = ⊥) : H.Hq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have h' := (H.barExt_mem_iff n z).mpr hz
  rw [h, Submodule.mem_bot] at h'
  exact (Submodule.mem_bot K).mpr (H.barExt.map_eq_zero_iff.mp h')

attribute [local instance] finite_type_Adj finite_type_S2

/-- First-kernel self-Ext algebra of `PGL₂ × PGL₂` as `Adj4 K`. -/
def cohomologyAdj : (Adj K).FirstExt ≃ₐ[K] Adj4 K :=
  (reductiveAdj K).maps.symbol.symm.trans (gradedAdj K)

theorem cohomologyAdj_degree (n : ℕ) (z : (Adj K).FirstExt) :
    z ∈ (Adj K).FirstExtq n ↔ (cohomologyAdj K z).val.IsHomogeneous n :=
  (symbol_symm_degree K (reductiveAdj K) n z).trans (gradedAdj_degree K n _)

theorem adjProj_pullExt (z : (Adj K).FirstExt) :
    (adjProj K).pullExt z = cohomologyS2 K (cohomologyAdj K z).val :=
  (pullExt_via_symbol K (reductiveS2 K) (reductiveAdj K) (adjProj K) z).trans
    (congrArg (reductiveS2 K).maps.symbol (adjProj_pullGrT K _))

/-- Normalized bar cup cohomology of `PGL₂ × PGL₂` as `Adj4 K`. -/
def cupAdj : (Adj K).H ≃ₐ[K] Adj4 K :=
  (Adj K).barExt.trans (cohomologyAdj K)

theorem cupAdj_degree (n : ℕ) (z : (Adj K).H) :
    z ∈ (Adj K).Hq n ↔ (cupAdj K z).val.IsHomogeneous n :=
  ((Adj K).barExt_mem_iff n z).symm.trans (cohomologyAdj_degree K n _)

theorem adjProj_pullH (z : (Adj K).H) :
    (adjProj K).pullH z = cupS2 K (cupAdj K z).val :=
  pullH_via_barExt K (adjProj K) z _ (adjProj_pullExt K ((Adj K).barExt z))

theorem no_odd_Adj {n : ℕ} (hn : Odd n) : (Adj K).FirstExtq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  apply (Submodule.mem_bot K).mpr
  apply (cohomologyAdj K).injective
  rw [map_zero]
  exact Subtype.ext (odd_zero_Adj4 K hn ((cohomologyAdj_degree K n z).mp hz) (cohomologyAdj K z).prop)

theorem cup_no_odd_Adj {n : ℕ} (hn : Odd n) : (Adj K).Hq n = ⊥ :=
  cup_no_odd_of_ext K (no_odd_Adj K hn)

/-- `dim_K (FirstExt_{PGL₂ × PGL₂})_2 = 6`. -/
theorem finrank_Adj_FirstExtq_two : Module.finrank K ((Adj K).FirstExtq 2) = 6 := by
  let e : (Adj K).FirstExtq 2 ≃ₗ[K] Adj4Deg2 K :=
    { toFun := fun x => ⟨cohomologyAdj K x.val, (cohomologyAdj_degree K 2 x.val).mp x.prop⟩
      invFun := fun p => ⟨(cohomologyAdj K).symm p.val,
        (cohomologyAdj_degree K 2 _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact p.prop)⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cohomologyAdj K) _ _)
      map_smul' := fun r x => Subtype.ext (map_smul (cohomologyAdj K) r x.val)
      left_inv := fun x => Subtype.ext ((cohomologyAdj K).symm_apply_apply x.val)
      right_inv := fun p => Subtype.ext ((cohomologyAdj K).apply_symm_apply p.val) }
  exact e.finrank_eq.trans (finrank_Adj4Deg2 K)

/-- `dim_K (H_{PGL₂ × PGL₂})_2 = 6`. -/
theorem finrank_Adj_Hq_two : Module.finrank K ((Adj K).Hq 2) = 6 := by
  let e : (Adj K).Hq 2 ≃ₗ[K] Adj4Deg2 K :=
    { toFun := fun x => ⟨cupAdj K x.val, (cupAdj_degree K 2 x.val).mp x.prop⟩
      invFun := fun p => ⟨(cupAdj K).symm p.val,
        (cupAdj_degree K 2 _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact p.prop)⟩
      map_add' := fun _ _ => Subtype.ext (map_add (cupAdj K) _ _)
      map_smul' := fun r x => Subtype.ext (map_smul (cupAdj K) r x.val)
      left_inv := fun x => Subtype.ext ((cupAdj K).symm_apply_apply x.val)
      right_inv := fun p => Subtype.ext ((cupAdj K).apply_symm_apply p.val) }
  exact e.finrank_eq.trans (finrank_Adj4Deg2 K)

end
end CharTwo.Coupled
