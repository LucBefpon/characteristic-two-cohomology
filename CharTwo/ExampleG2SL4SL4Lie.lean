import CharTwo.ExampleG2SL4SL4Reductive
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-!
# Tangent space, cotangent ring, Lie algebra, and restricted square of `SL₄`

Identifies the cotangent ring `(SL4.group K).Q` with the 15-variable polynomial ring
`P15 K`, proves `d(Z_{ij}) = (Z²)_{ij}`, identifies `(SL4.group K).lie ≃ₗ[K] sl4 K`
(15-dimensional traceless `4 × 4` matrices) with restricted square equal to the matrix
square `z²` and Lie bracket equal to the matrix commutator `xy + yx`, and computes
the adjoint conjugation action.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest MvPolynomial Symbol Symbol.Jets
open scoped TensorProduct

variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] coord_char

/-! ### Determinant linearization for `4 × 4` matrices -/

private theorem perm_two_moved {σ : Equiv.Perm (Fin 4)} (hσ : σ ≠ 1) :
    ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ σ i₁ ≠ i₁ ∧ σ i₂ ≠ i₂ := by
  have hex : ∃ i₁ : Fin 4, σ i₁ ≠ i₁ := by
    by_contra h
    push Not at h
    exact hσ (Equiv.Perm.ext h)
  obtain ⟨i₁, hi₁⟩ := hex
  refine ⟨i₁, σ i₁, hi₁.symm, hi₁, fun h => hi₁ (σ.injective h)⟩

private theorem linearJet_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → Coord K) :
    (group K).linearJet (∏ i ∈ s, a i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, (group K).ε (a j)) • (group K).linearJet (a i) := by
  induction s using Finset.induction with
  | empty =>
    simp [AffineGroup.linearJet_one]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, AffineGroup.linearJet_product, ih, Finset.sum_insert hx,
      Finset.erase_insert hx, map_prod, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hix : i ≠ x := fun h => hx (h ▸ hi)
    rw [Finset.erase_insert_of_ne hix.symm, Finset.prod_insert (by simp [hx]), smul_smul]

abbrev Z (i j : Fin 4) : (group K).Q := (group K).linearJet (entry K i j)

theorem trace_jet : Z K 0 0 + Z K 1 1 + Z K 2 2 + Z K 3 3 = 0 := by
  have hdet := congrArg (group K).linearJet (det_relation K)
  rw [AffineGroup.linearJet_one, Matrix.det_apply, map_sum] at hdet
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (group K).linearJet (Equiv.Perm.sign σ • ∏ i : Fin 4, Matrix.of (entry K) (σ i) i) =
        if σ = 1 then ∑ i : Fin 4, Z K i i else 0 := by
    intro σ
    rw [Units.smul_def, map_zsmul]
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, ite_true, Equiv.Perm.one_apply,
        Matrix.of_apply]
      rw [linearJet_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, (group K).ε (entry K j j) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [counit]; simp
      rw [hprod, one_smul]
    · rw [ite_eq_right hσ]
      obtain ⟨i₁, i₂, hne, hm1, hm2⟩ := perm_two_moved hσ
      have h0 : (group K).linearJet (∏ i : Fin 4, entry K (σ i) i) = 0 := by
        rw [linearJet_prod]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          by_cases h1 : i₁ = i
          · exact ⟨i₂, Finset.mem_erase.mpr ⟨h1 ▸ hne.symm, Finset.mem_univ _⟩, hm2⟩
          · exact ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, hm1⟩
        obtain ⟨j, hj, hmj⟩ := hex
        have hzero : (group K).ε (entry K (σ j) j) = 0 := by rw [counit]; simp [hmj]
        rw [Finset.prod_eq_zero hj hzero, zero_smul]
      change ((Equiv.Perm.sign σ : ℤ) • (group K).linearJet (∏ i : Fin 4, entry K (σ i) i)) = 0
      rw [h0, smul_zero]
  simp_rw [hterm] at hdet
  rw [Finset.sum_ite_eq' Finset.univ (1 : Equiv.Perm (Fin 4)), ite_eq_left (Finset.mem_univ _),
    Fin.sum_univ_four] at hdet
  exact hdet

theorem Z_33 : Z K 3 3 = Z K 0 0 + Z K 1 1 + Z K 2 2 := by
  have h := trace_jet K
  have h2 : CharP (group K).Q 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (group K).Q) 2 (by decide)
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; rwa [add_comm] at h)

theorem jet_ext {R : Type} [CommRing R] [Algebra K R] {p q : (group K).Q →ₐ[K] R}
    (h : ∀ i j : Fin 4, (i, j) ≠ (3, 3) → p (Z K i j) = q (Z K i j)) : p = q := by
  have hall (i j : Fin 4) : p (Z K i j) = q (Z K i j) := by
    by_cases hij : (i, j) = (3, 3)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      rw [Z_33, map_add, map_add, map_add, map_add,
        h 0 0 (by decide), h 1 1 (by decide), h 2 2 (by decide)]
    · exact h i j hij
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  rw [vector_apply, vector_apply]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) z
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, AlgHom.commutes, linearJet_scalar, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    have hi : p ((group K).linearJet (quotient K (X i))) =
        q ((group K).linearJet (quotient K (X i))) := hall i.1 i.2
    change p ((group K).linearJet (quotient K _)) = q ((group K).linearJet (quotient K _))
    rw [map_mul, linearJet_product, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hi]
    exact congrArg (fun y => _ + _ • y) hf

private theorem prod_one_add_eps {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (g : ι → Trunc R 2) :
    ∏ i ∈ s, ((1 : Trunc R 2) + epsilon R * g i) =
      1 + epsilon R * ∑ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_insert hx]
    have he : epsilon R * epsilon R = 0 := epsilon_square R
    calc
      (1 + epsilon R * g x) * (1 + epsilon R * ∑ i ∈ s, g i) =
          1 + epsilon R * (g x + ∑ i ∈ s, g i) + (epsilon R * epsilon R) * (g x * ∑ i ∈ s, g i) := by
        ring
      _ = 1 + epsilon R * (g x + ∑ i ∈ s, g i) := by rw [he, zero_mul, add_zero]

omit [Field K] [CharP K 2] in
theorem tangent_det {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) :
    (identityPlus M).det = 1 := by
  let f := algebraMap R (Trunc R 2)
  let e := epsilon R
  have he : e * e = 0 := epsilon_square R
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      Equiv.Perm.sign σ • ∏ i : Fin 4, (identityPlus M) (σ i) i =
        if σ = 1 then (1 : Trunc R 2) else 0 := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.sign_one, one_smul, ite_true, Equiv.Perm.one_apply]
      have hdiag (i : Fin 4) : identityPlus M i i = 1 + e * f (M i i) := by
        change (1 : Matrix (Fin 4) (Fin 4) (Trunc R 2)) i i + e * f (M i i) = 1 + e * f (M i i)
        simp
      rw [Finset.prod_congr rfl fun i _ => hdiag i, prod_one_add_eps]
      have htr : ∑ i : Fin 4, f (M i i) = 0 := by
        rw [← map_sum]; exact (congrArg f hM).trans (map_zero f)
      rw [htr, mul_zero, add_zero]
    · rw [ite_eq_right hσ]
      obtain ⟨i₁, i₂, hne, hm1, hm2⟩ := perm_two_moved hσ
      have hprod0 : ∏ i : Fin 4, (identityPlus M) (σ i) i = 0 := by
        have h1 : i₁ ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ _
        have h2 : i₂ ∈ (Finset.univ : Finset (Fin 4)).erase i₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h1, ← Finset.mul_prod_erase _ _ h2]
        have ha : identityPlus M (σ i₁) i₁ = e * f (M (σ i₁) i₁) := by
          change (1 : Matrix (Fin 4) (Fin 4) (Trunc R 2)) (σ i₁) i₁ + e * f (M (σ i₁) i₁) = _
          simp [hm1]
        have hb : identityPlus M (σ i₂) i₂ = e * f (M (σ i₂) i₂) := by
          change (1 : Matrix (Fin 4) (Fin 4) (Trunc R 2)) (σ i₂) i₂ + e * f (M (σ i₂) i₂) = _
          simp [hm2]
        rw [ha, hb]
        set P : Trunc R 2 := ∏ x ∈ (Finset.univ.erase i₁).erase i₂, identityPlus M (σ x) x
        calc
          e * f (M (σ i₁) i₁) * (e * f (M (σ i₂) i₂) * P) =
              (e * e) * (f (M (σ i₁) i₁) * f (M (σ i₂) i₂) * P) := by ring
          _ = 0 := by rw [he, zero_mul]
      rw [hprod0, smul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (1 : Equiv.Perm (Fin 4)), ite_eq_left (Finset.mem_univ _)]

/-! ### Cotangent ring `P15 K ≃ₐ[K] (group K).Q` -/

section Cotangent
variable {R : Type} [CommRing R] [Algebra K R]

omit [Field K] [CharP K 2] [Algebra K R] in
def dual (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) : Mat (Trunc R 2) :=
  .mk (identityPlus M) (tangent_det M hM)

def dualPoint (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) :
    (group K).Point (Trunc R 2) :=
  ⟨evaluate K (dual M hM)⟩

omit [CharP K 2] in
theorem dual_origin (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) :
    Point.extend (origin K R) (dualPoint K M hM) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j
  change origin K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry, Point.one_eval, counit]
  have he := congrArg (fun N : Matrix (Fin 4) (Fin 4) R => N i j)
    (origin_identityPlus (K := K) M)
  refine he.trans ?_
  change (1 : Matrix (Fin 4) (Fin 4) R) i j = algebraMap K R ((1 : Matrix _ _ K) i j)
  simp only [Matrix.one_apply, apply_ite (algebraMap K R), map_zero, map_one]

def atMatrix (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) : (group K).Q →ₐ[K] R :=
  (group K).ofVector ((DualTest.slope K R).comp (dualPoint K M hM).eval.toLinearMap)

theorem atMatrix_entry (M : Matrix (Fin 4) (Fin 4) R) (hM : M.trace = 0) (i j : Fin 4) :
    atMatrix K M hM (Z K i j) = M i j := by
  have hder := slope_derives (dualPoint K M hM)
  rw [dual_origin] at hder
  rw [← vector_apply, atMatrix, vector_ofVector _ hder]
  change DualTest.slope K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry]
  exact congrArg (fun N : Matrix (Fin 4) (Fin 4) R => N i j)
    (slope_identityPlus (K := K) M)

abbrev LieIdx := {p : Fin 4 × Fin 4 // p ≠ (3, 3)}
abbrev P15 := MvPolynomial LieIdx K

def readMatrix (p : (group K).Q →ₐ[K] R) : {M : Matrix (Fin 4) (Fin 4) R // M.trace = 0} :=
  ⟨Matrix.of fun i j => p (Z K i j), by
    rw [Matrix.trace, Fin.sum_univ_four]
    change p (Z K 0 0) + p (Z K 1 1) + p (Z K 2 2) + p (Z K 3 3) = 0
    rw [← map_add, ← map_add, ← map_add, trace_jet, map_zero]⟩

def tangent (R : Type) [CommRing R] [Algebra K R] :
    ((group K).Q →ₐ[K] R) ≃ {M : Matrix (Fin 4) (Fin 4) R // M.trace = 0} where
  toFun := readMatrix K
  invFun M := atMatrix K M.val M.prop
  left_inv _ := jet_ext K fun i j _ => atMatrix_entry K _ _ i j
  right_inv M := Subtype.ext (Matrix.ext fun i j => atMatrix_entry K M.val M.prop i j)

theorem tangent_entries (p : (group K).Q →ₐ[K] R) (i j : Fin 4) :
    (group K).vector p (entry K i j) = (tangent K R p).val i j :=
  (group K).vector_apply p (entry K i j)

def tangentMap : P15 K →ₐ[K] (group K).Q :=
  aeval fun t : LieIdx => Z K t.val.1 t.val.2

theorem tangentMap_X (t : LieIdx) : tangentMap K (X t) = Z K t.val.1 t.val.2 :=
  aeval_X _ t

def genericTraceless : Matrix (Fin 4) (Fin 4) (P15 K) :=
  Matrix.of fun i j =>
    if h : (i, j) = (3, 3) then
      X ⟨(0, 0), by decide⟩ + X ⟨(1, 1), by decide⟩ + X ⟨(2, 2), by decide⟩
    else X ⟨(i, j), h⟩

theorem genericTraceless_trace : (genericTraceless K).trace = 0 := by
  have h2 : CharP (P15 K) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (P15 K)) 2 (by decide)
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, genericTraceless, Matrix.of_apply, dite_true,
    show ((0 : Fin 4), (0 : Fin 4)) ≠ (3, 3) by decide,
    show ((1 : Fin 4), (1 : Fin 4)) ≠ (3, 3) by decide,
    show ((2 : Fin 4), (2 : Fin 4)) ≠ (3, 3) by decide, dite_false]
  exact CharTwo.add_self_eq_zero _

def cotangentInv : (group K).Q →ₐ[K] P15 K :=
  atMatrix K (genericTraceless K) (genericTraceless_trace K)

theorem cotangent_left : (cotangentInv K).comp (tangentMap K) = AlgHom.id K (P15 K) := by
  apply MvPolynomial.algHom_ext
  intro t
  rw [AlgHom.comp_apply, AlgHom.id_apply, tangentMap_X, cotangentInv, atMatrix_entry]
  change (if h : (t.val.1, t.val.2) = (3, 3) then _ else X ⟨(t.val.1, t.val.2), h⟩) = X t
  rw [dite_eq_right t.prop]

theorem cotangent_right : (tangentMap K).comp (cotangentInv K) = AlgHom.id K (group K).Q := by
  apply jet_ext K
  intro i j hij
  rw [AlgHom.comp_apply, AlgHom.id_apply, cotangentInv, atMatrix_entry]
  change tangentMap K (if h : (i, j) = (3, 3) then _ else X ⟨(i, j), h⟩) = Z K i j
  rw [dite_eq_right hij, tangentMap_X]

def cotangent : P15 K ≃ₐ[K] (group K).Q :=
  AlgEquiv.ofAlgHom (tangentMap K) (cotangentInv K) (cotangent_right K) (cotangent_left K)

theorem jet_initial {z : Coord K} (hz : z ∈ (group K).m ^ 1) :
    (group K).initial (reductive K).smooth z hz = (group K).linearJet z :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem hz).symm).trans ((group K).adicIso_linearSymbol _ _)

end Cotangent

/-! ### Differential, restricted square, `lieEquiv : (group K).lie ≃ₗ[K] sl4 K`, and conjugation -/

def δ (i j : Fin 4) : Coord K :=
  entry K i j - (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j

omit [CharP K 2] in
theorem δ_mem (i j : Fin 4) : δ K i j ∈ (group K).m := by
  rw [δ, AffineGroup.mem_m, map_sub, counit]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [CharP K 2] in
theorem σ_δ_mem (i j : Fin 4) : (group K).σ (δ K i j) ∈ (group K).m := by
  rw [AffineGroup.mem_m, AffineGroup.counit_inv]
  exact ((group K).mem_m _).mp (δ_mem K i j)

omit [CharP K 2] in
theorem entry_eq_one_add_δ (i j : Fin 4) :
    entry K i j = (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j + δ K i j := by
  rw [δ, add_sub_cancel]

omit [CharP K 2] in
theorem σ_entry_eq_one_add_σ_δ (i j : Fin 4) :
    (group K).σ (entry K i j) =
      (1 : Matrix (Fin 4) (Fin 4) (Coord K)) i j + (group K).σ (δ K i j) := by
  have h := congrArg (group K).σ (entry_eq_one_add_δ K i j)
  rw [map_add] at h
  refine h.trans ?_
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem δ_transfer_eq (i j : Fin 4) :
    δ K i j + (group K).σ (δ K i j) =
      ∑ k : Fin 4, δ K i k * (group K).σ (δ K k j) := by
  let M : Matrix (Fin 4) (Fin 4) (Coord K) := Matrix.of (δ K)
  let M' : Matrix (Fin 4) (Fin 4) (Coord K) := Matrix.of fun a b => (group K).σ (δ K a b)
  have h1 : (generic K).val = 1 + M := by
    ext a b; exact entry_eq_one_add_δ K a b
  have h2 : (generic K)⁻¹.val = 1 + M' := by
    ext a b
    exact (inverse K a b).symm.trans (σ_entry_eq_one_add_σ_δ K a b)
  have hmul : (1 + M) * (1 + M') = (1 : Matrix (Fin 4) (Fin 4) (Coord K)) := by
    rw [← h1, ← h2]
    exact congrArg Subtype.val (mul_inv_cancel (generic K))
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, add_assoc] at hmul
  have hz : M + M' + M * M' = 0 := by
    have h0 := congrArg (fun X => X - 1) hmul
    simp only [add_sub_cancel_left, sub_self] at h0
    rw [← add_assoc, add_comm M' M] at h0
    exact h0
  have heq := congrFun (congrFun hz i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at heq
  have hsub : (M + M') i j - (M * M') i j = 0 := by
    rw [CharTwo.sub_eq_add]
    exact heq
  exact sub_eq_zero.mp hsub

theorem δ_transfer_mem_sq (i j : Fin 4) :
    δ K i j + (group K).σ (δ K i j) ∈ (group K).m ^ 2 := by
  rw [δ_transfer_eq]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (δ_mem K i k) (σ_δ_mem K k j)

theorem δ_transfer_mod_cube (i j : Fin 4) :
    (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 4, δ K i k * δ K k j ∈ (group K).m ^ 3 := by
  have hcalc :
      (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 4, δ K i k * δ K k j =
        ∑ k : Fin 4, δ K i k * (δ K k j + (group K).σ (δ K k j)) := by
    rw [δ_transfer_eq, CharTwo.sub_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, add_comm]
  rw [hcalc]
  refine Ideal.sum_mem _ fun k _ => ?_
  have h1 : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
  exact mul_pow_mem h1 (δ_transfer_mem_sq K k j)

abbrev init {n : ℕ} (x : Coord K) (hx : x ∈ (group K).m ^ n) :=
  (group K).initial (reductive K).smooth x hx

theorem δ_initial (i j : Fin 4) (h : δ K i j ∈ (group K).m ^ 1) :
    init K (δ K i j) h = Z K i j := by
  rw [init, jet_initial, δ, map_sub]
  by_cases hij : i = j
  · subst hij; simp [AffineGroup.linearJet_one]
  · simp [hij]

theorem d_Z (i j : Fin 4) :
    (group K).polyD.d (Z K i j) = ∑ k : Fin 4, Z K i k * Z K k j := by
  have h1 : δ K i j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i j
  have hsq : ∑ k : Fin 4, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
    refine Ideal.sum_mem _ fun k _ => ?_
    have ha : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
    have hb : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
    exact mul_pow_mem ha hb
  rw [← δ_initial K i j h1, (group K).inversion_d (reductive K).smooth h1]
  have hmod :
      init K (δ K i j + (group K).σ (δ K i j)) ((group K).inversion_raises h1) =
        init K (∑ k : Fin 4, δ K i k * δ K k j) hsq :=
    congrArg ((group K).adicIso (reductive K).smooth)
      ((term_eq_iff (adic (group K).m) _ hsq).mpr (δ_transfer_mod_cube K i j))
  refine hmod.trans ?_
  have hsum : ∀ (S : Finset (Fin 4)) (hS : ∑ k ∈ S, δ K i k * δ K k j ∈ (group K).m ^ 2),
      init K (∑ k ∈ S, δ K i k * δ K k j) hS = ∑ k ∈ S, Z K i k * Z K k j := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      intro hS
      change (group K).initial (reductive K).smooth 0 hS = 0
      exact (group K).initial_zero_iff (reductive K).smooth hS |>.mpr (zero_mem _)
    | insert a s ha ih =>
      intro hS
      have hterm : δ K i a * δ K a j ∈ (group K).m ^ 2 := by
        have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
        have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
        exact mul_pow_mem h1a h1b
      have hrest : ∑ k ∈ s, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
        refine Ideal.sum_mem _ fun k _ => ?_
        have h1a : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
        have h1b : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
        exact mul_pow_mem h1a h1b
      have heq : ∑ k ∈ insert a s, δ K i k * δ K k j =
          δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j := Finset.sum_insert ha
      have hadd :
          init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j) hterm + init K (∑ k ∈ s, δ K i k * δ K k j) hrest := by
        have hcong : init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j) (add_mem hterm hrest) :=
          congrArg ((group K).adicIso (reductive K).smooth) (term_congr _ heq)
        exact hcong.trans ((congrArg ((group K).adicIso (reductive K).smooth)
          (term_add (adic (group K).m) hterm hrest).symm).trans (map_add _ _ _))
      rw [hadd, Finset.sum_insert ha, ih hrest]
      congr 1
      have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
      have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
      exact ((group K).initial_mul (reductive K).smooth h1a h1b).trans
        (congrArg₂ (· * ·) (δ_initial K i a h1a) (δ_initial K a j h1b))
  exact hsum Finset.univ hsq

theorem equations :
    (group K).polyD.equations =
      Ideal.span (Set.range fun p : Fin 4 × Fin 4 => ∑ k : Fin 4, Z K p.1 k * Z K k p.2) := by
  apply le_antisymm
  · let I := Ideal.span (Set.range fun p : Fin 4 × Fin 4 => ∑ k : Fin 4, Z K p.1 k * Z K k p.2)
    apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := (cotangent K).surjective x
    change (group K).polyD.d (tangentMap K p) ∈ I
    induction p using MvPolynomial.induction_on with
    | C a => rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]; exact I.zero_mem
    | add p q hp hq => rw [map_add, map_add]; exact I.add_mem hp hq
    | mul_X p t hp =>
      have ht : (group K).polyD.d (tangentMap K (X t)) ∈ I := by
        rw [tangentMap_X, d_Z]
        exact Ideal.subset_span ⟨t.val, rfl⟩
      rw [map_mul, Differential.product]
      exact I.add_mem (I.mul_mem_left _ ht) (I.mul_mem_left _ hp)
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact Ideal.subset_span ⟨Z K p.1 p.2, d_Z K p.1 p.2⟩

/-- The Lie algebra `sl₄(K)` of traceless `4 × 4` matrices over `K`. -/
def sl4 : Submodule K (Matrix (Fin 4) (Fin 4) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 4) K K)

omit [CharP K 2] in
theorem mem_sl4 (M : Matrix (Fin 4) (Fin 4) K) : M ∈ sl4 K ↔ M.trace = 0 := Iff.rfl

theorem at_jet (x : (group K).lie) (f : Coord K) :
    (group K).model.atVector x ((group K).linearJet f) = x.val.lin f :=
  (group K).model.atVector_linear _ _

def lieMap : (group K).lie →ₗ[K] sl4 K where
  toFun x := ⟨Matrix.of fun i j => x.val.lin (entry K i j), by
    rw [mem_sl4, Matrix.trace, Fin.sum_univ_four]
    change x.val.lin (entry K 0 0) + x.val.lin (entry K 1 1) +
      x.val.lin (entry K 2 2) + x.val.lin (entry K 3 3) = 0
    rw [← at_jet, ← at_jet, ← at_jet, ← at_jet, ← map_add, ← map_add, ← map_add,
      trace_jet, map_zero]⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)

theorem lieMap_tangent (x : (group K).lie) :
    (lieMap K x).val = (tangent K K ((group K).model.atVector x)).val := by
  ext i j
  exact (at_jet K x (entry K i j)).symm

theorem lieMap_injective : Function.Injective (lieMap K) := by
  intro x y h
  have ht : tangent K K ((group K).model.atVector x) =
      tangent K K ((group K).model.atVector y) :=
    Subtype.ext ((lieMap_tangent K x).symm.trans ((congrArg Subtype.val h).trans (lieMap_tangent K y)))
  have he := (tangent K K).injective ht
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [← at_jet, ← at_jet, he]

theorem lieMap_surjective : Function.Surjective (lieMap K) := by
  intro M
  let p := atMatrix K M.val M.prop
  let x : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨x, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  exact atMatrix_entry K M.val M.prop i j

def lieEquiv : (group K).lie ≃ₗ[K] sl4 K :=
  LinearEquiv.ofBijective (lieMap K) ⟨lieMap_injective K, lieMap_surjective K⟩

theorem lieEquiv_apply (x : (group K).lie) (i j : Fin 4) :
    (lieEquiv K x).val i j = x.val.lin (entry K i j) := rfl

theorem lie_dimension : Module.finrank K (group K).lie = 15 := by
  rw [(lieEquiv K).finrank_eq]
  let e : sl4 K ≃ₗ[K] (LieIdx → K) :=
    { toFun := fun M t => M.val t.val.1 t.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Matrix.of fun i j =>
          if h : (i, j) = (3, 3) then
            y ⟨(0, 0), by decide⟩ + y ⟨(1, 1), by decide⟩ + y ⟨(2, 2), by decide⟩
          else y ⟨(i, j), h⟩, by
        rw [mem_sl4, Matrix.trace, Fin.sum_univ_four]
        simp only [Matrix.diag_apply, Matrix.of_apply, dite_true,
          show ((0 : Fin 4), (0 : Fin 4)) ≠ (3, 3) by decide,
          show ((1 : Fin 4), (1 : Fin 4)) ≠ (3, 3) by decide,
          show ((2 : Fin 4), (2 : Fin 4)) ≠ (3, 3) by decide, dite_false]
        exact CharTwo.add_self_eq_zero _⟩
      left_inv := fun M => by
        apply Subtype.ext
        ext i j
        by_cases hij : (i, j) = (3, 3)
        · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
          simp only [Matrix.of_apply, dite_true]
          have htr : M.val 0 0 + M.val 1 1 + M.val 2 2 + M.val 3 3 = 0 :=
            (Fin.sum_univ_four _).symm.trans M.prop
          exact (sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; rwa [add_comm] at htr)).symm
        · change (if h : (i, j) = (3, 3) then _ else M.val i j) = M.val i j
          rw [dite_eq_right hij]
      right_inv := fun y => by
        funext t
        change (if h : (t.val.1, t.val.2) = (3, 3) then _ else y ⟨(t.val.1, t.val.2), h⟩) = y t
        rw [dite_eq_right t.prop] }
  rw [e.finrank_eq, Module.finrank_pi]
  decide

theorem lie_rsq (x : (group K).lie) :
    (lieEquiv K ((group K).rsq x)).val = (lieEquiv K x).val * (lieEquiv K x).val := by
  ext i j
  have hv := ((group K).polynomial_d ((group K).jetCovector (entry K i j)) x).symm
  change (lieEquiv K ((group K).rsq x)).val i j =
    (group K).model.atVector x ((group K).polyD.d (Z K i j)) at hv
  rw [hv, d_Z, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, at_jet, at_jet]
  rfl

theorem lie_bracket_val (x y : (group K).lie) :
    (lieEquiv K ⟨x.val * y.val + y.val * x.val, lie_bracket x.property y.property⟩).val =
      (lieEquiv K x).val * (lieEquiv K y).val + (lieEquiv K y).val * (lieEquiv K x).val := by
  have hpol : (⟨x.val * y.val + y.val * x.val, lie_bracket x.property y.property⟩ : (group K).lie) =
      (group K).rsq (x + y) + (group K).rsq x + (group K).rsq y := by
    apply Subtype.ext
    change x.val * y.val + y.val * x.val =
      (x.val + y.val) * (x.val + y.val) + x.val * x.val + y.val * y.val
    rw [add_mul, mul_add, mul_add]
    have h2 (u : (group K).Dual) : u + u = 0 := CharTwo.twice K u
    calc
      x.val * y.val + y.val * x.val
          = (x.val * x.val + x.val * x.val) + (y.val * y.val + y.val * y.val) +
              (x.val * y.val + y.val * x.val) := by rw [h2, h2, zero_add, zero_add]
      _ = (x.val * x.val + x.val * y.val + (y.val * x.val + y.val * y.val)) +
            x.val * x.val + y.val * y.val := by abel
  rw [hpol, map_add, map_add, Submodule.coe_add, Submodule.coe_add, lie_rsq, lie_rsq, lie_rsq,
    map_add, Submodule.coe_add, add_mul, mul_add, mul_add]
  have h2m (A : Matrix (Fin 4) (Fin 4) K) : A + A = 0 := CharTwo.twice K A
  calc
    (lieEquiv K x).val * (lieEquiv K x).val + (lieEquiv K x).val * (lieEquiv K y).val +
        ((lieEquiv K y).val * (lieEquiv K x).val + (lieEquiv K y).val * (lieEquiv K y).val) +
        (lieEquiv K x).val * (lieEquiv K x).val + (lieEquiv K y).val * (lieEquiv K y).val
      = ((lieEquiv K x).val * (lieEquiv K x).val + (lieEquiv K x).val * (lieEquiv K x).val) +
        ((lieEquiv K y).val * (lieEquiv K y).val + (lieEquiv K y).val * (lieEquiv K y).val) +
        ((lieEquiv K x).val * (lieEquiv K y).val + (lieEquiv K y).val * (lieEquiv K x).val) := by abel
    _ = _ := by rw [h2m, h2m, zero_add, zero_add]

omit [CharP K 2] in
theorem conjugate_pull_entry (g : (group K).Point K) (i j : Fin 4) :
    (conjugate g).pull (entry K i j) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        (points K K g⁻¹ i r * points K K g s j) • entry K r s := by
  change ((base (Coord K) g)⁻¹ * (group K).generic * base (Coord K) g).eval (entry K i j) = _
  rw [← base_inv, ← points_entry, map_mul, map_mul]
  have hb (h : (group K).Point K) (a b : Fin 4) :
      points K (Coord K) (base (Coord K) h) a b = algebraMap K (Coord K) (points K K h a b) := rfl
  have hg : points K (Coord K) (group K).generic = generic K :=
    Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl
  rw [hg]
  change (((points K (Coord K) (base (Coord K) g⁻¹)).val * (generic K).val) *
    (points K (Coord K) (base (Coord K) g)).val) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hb, hb, generic_entry, Algebra.smul_def (R := K) (A := Coord K), map_mul]
  ring

theorem lie_conj (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g).tangent x)).val =
      (points K K g⁻¹).val * (lieEquiv K x).val * (points K K g).val := by
  ext i j
  change x.val.lin ((conjugate g).pull (entry K i j)) = _
  rw [conjugate_pull_entry, map_sum]
  change ∑ r : Fin 4, x.val.lin (∑ s : Fin 4, _) =
    ∑ s : Fin 4, (∑ r : Fin 4, points K K g⁻¹ i r * (lieEquiv K x).val r s) * points K K g s j
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [lieEquiv_apply]
  ring

theorem lie_conj_inv (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g⁻¹).tangent x)).val =
      (points K K g).val * (lieEquiv K x).val * (points K K g⁻¹).val := by
  rw [lie_conj, inv_inv]

end
end CharTwo.G2SL4.SL4
