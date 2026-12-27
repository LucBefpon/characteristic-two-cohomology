import CharTwo.ExampleSp4Basis

/-!
# Bidegree basis, degree-2 dimensions, and base change for `B' K`

Refining the diamond-lemma free `SPoly K`-module equivalence `nfEquiv` to a
`K`-linear basis indexed by `BIdx := (Fin 4 →₀ ℕ) × NF` (completely independent
of the base field `K`), we prove:
1. Every normal-form basis element `basisElem K p` is bihomogeneous of explicit
   bidegree `(idxA p, idxB p)`, identifying `bidegPiece K a b` with the
   corresponding basis slice (`mem_bidegPiece_iff_basisEquiv`,
   `bidegPieceEquiv`).
2. `degPiece K 2 = bidegPiece K 2 0 ⊔ bidegPiece K 0 1` (disjoint).
3. Explicit dimensions and spanning sets in low degrees:
   - `Module.finrank K (bidegPiece K 1 0) = 4`,
   - `Module.finrank K (bidegPiece K 2 0) = 10` (spanned by `vB i * vB j`),
   - `Module.finrank K (bidegPiece K 0 1) = 5` (spanned by the 5 independent `pB`),
   - `Module.finrank K (degPiece K 2) = 15`.
4. Field-extension base change `baseChangeB' K L : B' K →ₐ[K] B' L` commutes
   with `basisEquiv`, hence is injective (`baseChangeB'_injective`), and admits
   `K`-linear retractions `retractB'`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open MvPolynomial

/-- Field-independent `K`-basis index of `B' K`: `(s-exponents, reduced b-monomial)`. -/
abbrev BIdx := (Fin 4 →₀ ℕ) × NF

/-- `(v, p)`-bidegree of an `SPoly` monomial (`s₀, s₄` have `(1, 0)`; `s₁, s₂` have `(0, 1)`). -/
def sDegA (d : Fin 4 →₀ ℕ) : ℕ := d 0 + d 3
def sDegB (d : Fin 4 →₀ ℕ) : ℕ := d 1 + d 2

/-- `(v, p)`-bidegree of a diagonal `b`-monomial (`b₁, b₄` have `(1, 0)`; `b₀, b₂, b₃` have `(0, 1)`). -/
def bDegA (m : BMon) : ℕ := m 1 + m 4
def bDegB (m : BMon) : ℕ := m 0 + m 2 + m 3

def idxA (p : BIdx) : ℕ := sDegA p.1 + bDegA p.2.val
def idxB (p : BIdx) : ℕ := sDegB p.1 + bDegB p.2.val

theorem sDegA_add (d₁ d₂ : Fin 4 →₀ ℕ) : sDegA (d₁ + d₂) = sDegA d₁ + sDegA d₂ := by
  simp only [sDegA, Finsupp.add_apply]; omega

theorem sDegB_add (d₁ d₂ : Fin 4 →₀ ℕ) : sDegB (d₁ + d₂) = sDegB d₁ + sDegB d₂ := by
  simp only [sDegB, Finsupp.add_apply]; omega

theorem bDegA_add (m₁ m₂ : BMon) : bDegA (m₁ + m₂) = bDegA m₁ + bDegA m₂ := by
  simp only [bDegA, Finsupp.add_apply]; omega

theorem bDegB_add (m₁ m₂ : BMon) : bDegB (m₁ + m₂) = bDegB m₁ + bDegB m₂ := by
  simp only [bDegB, Finsupp.add_apply]; omega

private theorem zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem zmod5_single_ne (a b : ZMod 5) (h : a ≠ b) (n : ℕ) :
    Finsupp.single a n b = 0 := by
  rw [Finsupp.single_apply, ite_eq_right h]

private theorem zmod5_single_apply_val (a b : ZMod 5) (n : ℕ) :
    Finsupp.single a n b = if a.val = b.val then n else 0 := by
  rw [Finsupp.single_apply]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (congrArg ZMod.val h)]
  · rw [ite_eq_right h, ite_eq_right (fun hv => h (ZMod.val_injective 5 hv))]

private theorem zmod5_val_1 : (1 : ZMod 5).val = 1 := rfl
private theorem zmod5_val_2 : (2 : ZMod 5).val = 2 := rfl
private theorem zmod5_val_3 : (3 : ZMod 5).val = 3 := rfl
private theorem zmod5_val_4 : (4 : ZMod 5).val = 4 := rfl

private theorem finsupp_sum_apply {α M ι : Type} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private theorem zmod5_single_isReduced (j : ZMod 5) (n : ℕ) :
    IsReduced (Finsupp.single j n) := by
  intro i
  rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl (zmod5_single_ne _ _ (by decide) n)
    | exact Or.inr (zmod5_single_ne _ _ (by decide) n)

private theorem zmod5_14_isReduced :
    IsReduced (Finsupp.single (1 : ZMod 5) 1 + Finsupp.single (4 : ZMod 5) 1) := by
  intro i
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
  · left; simp [Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_4]
  · right
    rw [show (1 : ZMod 5) + 1 = 2 by rfl]
    simp [Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_2, zmod5_val_4]
  · left; simp [Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_2, zmod5_val_4]
  · left; simp [Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_3, zmod5_val_4]
  · right
    rw [show (4 : ZMod 5) + 1 = 0 by rfl]
    simp [Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_4]

private theorem fin4_eq_of_values (d : Fin 4 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) +
        Finsupp.single 2 (d 2) + Finsupp.single 3 (d 3) := by
  ext i; fin_cases i <;> simp

private theorem zmod5_eq_of_values (m : BMon) :
    m = Finsupp.single (0 : ZMod 5) (m 0) + Finsupp.single (1 : ZMod 5) (m 1) +
        Finsupp.single (2 : ZMod 5) (m 2) + Finsupp.single (3 : ZMod 5) (m 3) +
        Finsupp.single (4 : ZMod 5) (m 4) := by
  ext i
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.add_apply, zmod5_single_apply_val,
      zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]

/-! ## Explicit `K`-basis equivalence `basisEquiv : B' K ≃ₗ[K] (BIdx →₀ K)` -/

section Basis
variable (K : Type) [Field K] [CharP K 2]

private def nfToFinsupp : NFMod K →ₗ[K] (BIdx →₀ K) where
  toFun f :=
    Finsupp.onFinset
      (f.support.biUnion fun u => (f u).support.image fun d => (d, u))
      (fun p => (f p.2).coeff p.1)
      (fun p hp => by
        rw [Finset.mem_biUnion]
        have hfu : f p.2 ≠ 0 := fun hz => hp (by rw [hz, AddMonoidAlgebra.coeff_zero]; rfl)
        exact ⟨p.2, Finsupp.mem_support_iff.mpr hfu,
          Finset.mem_image_of_mem _ (mem_support_iff.mpr hp)⟩)
  map_add' f g := by
    apply Finsupp.ext; intro p
    simp only [Finsupp.onFinset_apply, Finsupp.add_apply]
    exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add (f p.2) (g p.2)) p.1
  map_smul' c f := by
    apply Finsupp.ext; intro p
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply]
    exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c (f p.2)) p.1

private def finsuppToNF : (BIdx →₀ K) →ₗ[K] NFMod K :=
  Finsupp.linearCombination K fun p : BIdx => Finsupp.single p.2 (monomial p.1 (1 : K))

omit [CharP K 2] in
private theorem finsuppToNF_single (p : BIdx) (c : K) :
    finsuppToNF K (Finsupp.single p c) = Finsupp.single p.2 (monomial p.1 c) := by
  rw [finsuppToNF, Finsupp.linearCombination_single, Finsupp.smul_single, smul_monomial,
    smul_eq_mul, mul_one]

private def nfModEquiv : NFMod K ≃ₗ[K] (BIdx →₀ K) :=
  LinearEquiv.ofLinearMap (nfToFinsupp K) (finsuppToNF K)
    (by
      apply Finsupp.lhom_ext'; intro p; apply LinearMap.ext; intro c
      change nfToFinsupp K (finsuppToNF K (Finsupp.single p c)) = Finsupp.single p c
      rw [finsuppToNF_single]
      apply Finsupp.ext; intro q
      simp only [nfToFinsupp, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
        Finsupp.single_apply]
      by_cases h2 : p.2 = q.2
      · rw [ite_eq_left h2, coeff_monomial]
        by_cases h1 : p.1 = q.1
        · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Prod.fst h))]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (congrArg Prod.snd h)),
          AddMonoidAlgebra.coeff_zero]; rfl)
    (by
      apply Finsupp.lhom_ext'; intro u; apply LinearMap.ext; intro s
      change finsuppToNF K (nfToFinsupp K (Finsupp.single u s)) = Finsupp.single u s
      induction s using MvPolynomial.induction_on' with
      | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]
      | monomial d c =>
        have hnf : nfToFinsupp K (Finsupp.single u (monomial d c)) = Finsupp.single (d, u) c := by
          apply Finsupp.ext; intro q
          simp only [nfToFinsupp, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
            Finsupp.single_apply]
          by_cases h2 : u = q.2
          · rw [ite_eq_left h2, coeff_monomial]
            by_cases h1 : d = q.1
            · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
            · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Prod.fst h))]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (congrArg Prod.snd h)),
              AddMonoidAlgebra.coeff_zero]; rfl
        rw [hnf, finsuppToNF_single])

/-- Field-independent `K`-basis equivalence `B' K ≃ₗ[K] (BIdx →₀ K)`. -/
def basisEquiv : B' K ≃ₗ[K] (BIdx →₀ K) :=
  (nfEquiv K).trans (nfModEquiv K)

theorem basisEquiv_apply (x : B' K) (p : BIdx) :
    basisEquiv K x p = (nfEquiv K x p.2).coeff p.1 := rfl

/-- The `p`-th normal-form `K`-basis element of `B' K`. -/
def basisElem (p : BIdx) : B' K :=
  (basisEquiv K).symm (Finsupp.single p 1)

theorem basisElem_eq (p : BIdx) :
    basisElem K p = sPolyToB' K (monomial p.1 1) * ofPent K (bMonPent K p.2.val) := by
  apply (nfEquiv K).injective
  have h1 : nfEquiv K (basisElem K p) = Finsupp.single p.2 (monomial p.1 1) := by
    rw [basisElem, basisEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    exact finsuppToNF_single K p 1
  rw [h1, nfEquiv_smul_sPoly]
  have h2 : nfEquiv K (ofPent K (bMonPent K p.2.val)) = Finsupp.single p.2 1 := by
    change pentNFEquiv K (toPent K (ofPent K (bMonPent K p.2.val))) = _
    have hinv : toPent K (ofPent K (bMonPent K p.2.val)) = bMonPent K p.2.val := by
      change (pentEquiv K) ((pentEquiv K).symm (bMonPent K p.2.val)) = bMonPent K p.2.val
      exact (pentEquiv K).apply_symm_apply _
    rw [hinv, bMonPent]
    change normPoly K (monomial p.2.val 1) = _
    rw [normPoly_monomial, one_smul, reduce_of_isReduced K p.2.prop]
  rw [h2, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem basisEquiv_basisElem (p q : BIdx) :
    basisEquiv K (basisElem K p) q = if p = q then 1 else 0 := by
  rw [basisElem, LinearEquiv.apply_symm_apply, Finsupp.single_apply]

/-! ## Bidegree compatibility of `basisElem` and `bidegPiece` -/

omit [CharP K 2] in
private theorem vB_mem_bidegPiece (i : Fin 4) : vB K i ∈ bidegPiece K 1 0 := by
  refine ⟨vGen K i, ?_, rfl⟩
  show vGen K i ∈ polyBideg K 1 0
  rw [mem_polyBideg_iff]
  intro d hd
  have h1 : d = Finsupp.single (Sum.inl i) 1 := by
    have := mem_support_iff.mp hd
    rw [vGen, coeff_X] at this
    by_contra hne
    exact this (ite_eq_right (Ne.symm hne))
  subst h1
  refine ⟨?_, by simp [pDeg]⟩
  simp only [vDeg, Finsupp.single_apply, Sum.inl.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [CharP K 2] in
private theorem pB_mem_bidegPiece (i j : Fin 4) : pB K i j ∈ bidegPiece K 0 1 := by
  refine ⟨pGen K i j, ?_, rfl⟩
  show pGen K i j ∈ polyBideg K 0 1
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

omit [CharP K 2] in
theorem one_mem_bidegPiece : (1 : B' K) ∈ bidegPiece K 0 0 := by
  refine ⟨1, ?_, map_one (presMk K)⟩
  show (1 : GenPoly K) ∈ polyBideg K 0 0
  rw [mem_polyBideg_iff]
  intro d hd
  have hd0 : d = 0 := by
    have := mem_support_iff.mp hd
    rw [coeff_one] at this
    by_contra hne
    exact this (ite_eq_right (Ne.symm hne))
  subst hd0
  exact ⟨by simp [vDeg], by simp [pDeg]⟩

omit [CharP K 2] in
theorem bidegPiece_mul {a₁ b₁ a₂ b₂ : ℕ} {x y : B' K}
    (hx : x ∈ bidegPiece K a₁ b₁) (hy : y ∈ bidegPiece K a₂ b₂) :
    x * y ∈ bidegPiece K (a₁ + a₂) (b₁ + b₂) := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  exact ⟨f * g, polyBideg_mul K hf hg, map_mul (presMk K) f g⟩

omit [CharP K 2] in
theorem bidegPiece_pow {a b : ℕ} (n : ℕ) {x : B' K} (hx : x ∈ bidegPiece K a b) :
    x ^ n ∈ bidegPiece K (n * a) (n * b) := by
  induction n with
  | zero => simpa using one_mem_bidegPiece K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact bidegPiece_mul K ih hx

omit [CharP K 2] in
theorem bidegProj_eq_self {a b : ℕ} {x : B' K} (hx : x ∈ bidegPiece K a b) :
    bidegProj K a b x = x := by
  rcases hx with ⟨f, hf, rfl⟩
  change bidegProj K a b (presMk K f) = presMk K f
  rw [bidegProj_mk]
  congr 1
  ext d
  rw [coeff_polyProjBideg]
  by_cases hd : d ∈ f.support
  · rw [ite_eq_left ((mem_polyBideg_iff K a b f).mp hf d hd)]
  · rw [notMem_support_iff.mp hd, ite_self]

omit [CharP K 2] in
theorem bidegProj_eq_zero {p q a b : ℕ} {x : B' K} (hx : x ∈ bidegPiece K p q)
    (hne : ¬ (p = a ∧ q = b)) : bidegProj K a b x = 0 := by
  rcases hx with ⟨f, hf, rfl⟩
  change bidegProj K a b (presMk K f) = 0
  rw [bidegProj_mk]
  have hz : polyProjBideg K a b f = 0 := by
    ext d
    rw [coeff_polyProjBideg, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hd : d ∈ f.support
    · have hdg := (mem_polyBideg_iff K p q f).mp hf d hd
      rw [ite_eq_right (fun hab => hne ⟨hdg.1.symm.trans hab.1, hdg.2.symm.trans hab.2⟩)]
    · rw [notMem_support_iff.mp hd, ite_self]
  rw [hz, map_zero]

omit [CharP K 2] in
theorem mem_bidegPiece_iff_proj (a b : ℕ) (x : B' K) :
    x ∈ bidegPiece K a b ↔ bidegProj K a b x = x := by
  constructor
  · exact bidegProj_eq_self K
  · intro h
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (presIdeal K) x
    rw [← h, bidegProj_mk]
    exact ⟨polyProjBideg K a b f, ⟨f, rfl⟩, rfl⟩

omit [CharP K 2] in
private theorem sPoly_monomial_eq (d : Fin 4 →₀ ℕ) :
    (monomial d (1 : K) : SPoly K) =
      X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3 := by
  have hX (i : Fin 4) (n : ℕ) : (X i : SPoly K) ^ n = monomial (Finsupp.single i n) 1 := by
    rw [X_pow_eq_monomial]
  rw [hX, hX, hX, hX, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
    mul_one, mul_one, mul_one]
  exact congrArg (fun x => monomial x (1 : K)) (fin4_eq_of_values d)

omit [CharP K 2] in
private theorem bMon_monomial_eq (m : BMon) :
    (monomial m (1 : SPoly K) : PentPoly K) =
      X (0 : ZMod 5) ^ m 0 * X (1 : ZMod 5) ^ m 1 * X (2 : ZMod 5) ^ m 2 *
      X (3 : ZMod 5) ^ m 3 * X (4 : ZMod 5) ^ m 4 := by
  have hX (i : ZMod 5) (n : ℕ) : (X i : PentPoly K) ^ n = monomial (Finsupp.single i n) 1 := by
    rw [X_pow_eq_monomial]
  rw [hX, hX, hX, hX, hX, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial, mul_one, mul_one, mul_one, mul_one]
  exact congrArg (fun x => monomial x (1 : SPoly K)) (zmod5_eq_of_values m)

omit [CharP K 2] in
private theorem sPoly_monomial_mem_bidegPiece (d : Fin 4 →₀ ℕ) :
    sPolyToB' K (monomial d 1) ∈ bidegPiece K (sDegA d) (sDegB d) := by
  rw [sPoly_monomial_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have h0 : sPolyToB' K (X 0) = vB K 0 := MvPolynomial.aeval_X _ 0
  have h1 : sPolyToB' K (X 1) = pB K 0 1 := MvPolynomial.aeval_X _ 1
  have h2 : sPolyToB' K (X 2) = pB K 1 2 := MvPolynomial.aeval_X _ 2
  have h3 : sPolyToB' K (X 3) = vB K 3 := MvPolynomial.aeval_X _ 3
  rw [h0, h1, h2, h3]
  have hm := bidegPiece_mul K
    (bidegPiece_mul K
      (bidegPiece_mul K (bidegPiece_pow K (d 0) (vB_mem_bidegPiece K 0))
        (bidegPiece_pow K (d 1) (pB_mem_bidegPiece K 0 1)))
      (bidegPiece_pow K (d 2) (pB_mem_bidegPiece K 1 2)))
    (bidegPiece_pow K (d 3) (vB_mem_bidegPiece K 3))
  simpa only [sDegA, sDegB, mul_one, mul_zero, add_zero, zero_add] using hm

private theorem bMon_mem_bidegPiece (m : BMon) :
    ofPent K (bMonPent K m) ∈ bidegPiece K (bDegA m) (bDegB m) := by
  rw [bMonPent, bMon_monomial_eq]
  simp only [map_mul, map_pow]
  have hb0 : ofPent K (pentMk K (X (0 : ZMod 5))) = pB K 0 3 := MvPolynomial.eval₂Hom_X' _ _ 0
  have hb1 : ofPent K (pentMk K (X (1 : ZMod 5))) = vB K 1 := MvPolynomial.eval₂Hom_X' _ _ 1
  have hb2 : ofPent K (pentMk K (X (2 : ZMod 5))) = pB K 0 2 := MvPolynomial.eval₂Hom_X' _ _ 2
  have hb3 : ofPent K (pentMk K (X (3 : ZMod 5))) = pB K 1 3 := MvPolynomial.eval₂Hom_X' _ _ 3
  have hb4 : ofPent K (pentMk K (X (4 : ZMod 5))) = vB K 2 := MvPolynomial.eval₂Hom_X' _ _ 4
  rw [hb0, hb1, hb2, hb3, hb4]
  have hm := bidegPiece_mul K
    (bidegPiece_mul K
      (bidegPiece_mul K
        (bidegPiece_mul K (bidegPiece_pow K (m 0) (pB_mem_bidegPiece K 0 3))
          (bidegPiece_pow K (m 1) (vB_mem_bidegPiece K 1)))
        (bidegPiece_pow K (m 2) (pB_mem_bidegPiece K 0 2)))
      (bidegPiece_pow K (m 3) (pB_mem_bidegPiece K 1 3)))
    (bidegPiece_pow K (m 4) (vB_mem_bidegPiece K 2))
  simpa only [bDegA, bDegB, mul_one, mul_zero, add_zero, zero_add] using hm

theorem basisElem_mem_bidegPiece (p : BIdx) :
    basisElem K p ∈ bidegPiece K (idxA p) (idxB p) := by
  rw [basisElem_eq]
  exact bidegPiece_mul K (sPoly_monomial_mem_bidegPiece K p.1) (bMon_mem_bidegPiece K p.2.val)

theorem basis_expansion (x : B' K) :
    x = ∑ p ∈ (basisEquiv K x).support, (basisEquiv K x p) • basisElem K p := by
  have h : basisEquiv K x =
      ∑ p ∈ (basisEquiv K x).support, (basisEquiv K x p) • Finsupp.single p (1 : K) := by
    conv_lhs => rw [← Finsupp.sum_single (basisEquiv K x), Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  apply (basisEquiv K).injective
  rw [map_sum]
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, basisElem, LinearEquiv.apply_symm_apply]

theorem bidegProj_basisEquiv (a b : ℕ) (x : B' K) (p : BIdx) :
    basisEquiv K (bidegProj K a b x) p =
      if idxA p = a ∧ idxB p = b then basisEquiv K x p else 0 := by
  conv_lhs => rw [basis_expansion K x]
  rw [map_sum, map_sum, finsupp_sum_apply]
  have hterm (q : BIdx) :
      basisEquiv K (bidegProj K a b ((basisEquiv K x q) • basisElem K q)) p =
        if idxA q = a ∧ idxB q = b then
          (if q = p then basisEquiv K x q else 0)
        else 0 := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : idxA q = a ∧ idxB q = b
    · rw [ite_eq_left h, ← h.1, ← h.2, bidegProj_eq_self K (basisElem_mem_bidegPiece K q),
        basisEquiv_basisElem]
      split_ifs <;> simp
    · rw [ite_eq_right h, bidegProj_eq_zero K (basisElem_mem_bidegPiece K q) h,
        map_zero, Finsupp.zero_apply, mul_zero]
  simp_rw [hterm]
  by_cases hp : p ∈ (basisEquiv K x).support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; split_ifs <;> simp
    · intro h'; exact absurd hp h'
  · have hz : basisEquiv K x p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hz, ite_self]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun he => hp (he ▸ hq)
    split_ifs <;> simp

theorem mem_bidegPiece_iff_basisEquiv (a b : ℕ) (x : B' K) :
    x ∈ bidegPiece K a b ↔ ∀ p ∈ (basisEquiv K x).support, idxA p = a ∧ idxB p = b := by
  rw [mem_bidegPiece_iff_proj]
  constructor
  · intro h p hp
    have hne : basisEquiv K x p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have heq := congrArg (fun y => basisEquiv K y p) h
    rw [bidegProj_basisEquiv] at heq
    by_contra hnot
    rw [ite_eq_right hnot] at heq
    exact hne heq.symm
  · intro h
    apply (basisEquiv K).injective
    apply Finsupp.ext; intro p
    rw [bidegProj_basisEquiv]
    by_cases hp : p ∈ (basisEquiv K x).support
    · rw [ite_eq_left (h p hp)]
    · rw [Finsupp.notMem_support_iff.mp hp, ite_self]

/-- The `(a, b)`-bidegree piece of `B' K` is isomorphic to functions supported on
normal-form basis elements of bidegree `(a, b)`. -/
def bidegPieceEquiv (a b : ℕ) :
    bidegPiece K a b ≃ₗ[K] ({p : BIdx // idxA p = a ∧ idxB p = b} →₀ K) where
  toFun x :=
    let emb : {q : BIdx // q ∈ (basisEquiv K x.val).support} ↪
        {p : BIdx // idxA p = a ∧ idxB p = b} :=
      ⟨fun p => ⟨p.val, (mem_bidegPiece_iff_basisEquiv K a b x.val).mp x.prop p.val p.prop⟩,
       fun p₁ p₂ h => Subtype.ext (show p₁.val = p₂.val from by injection h)⟩
    Finsupp.onFinset
      ((basisEquiv K x.val).support.attach.map emb)
      (fun p => basisEquiv K x.val p.val)
      (fun p hp => by
        rw [Finset.mem_map]
        exact ⟨⟨p.val, Finsupp.mem_support_iff.mpr hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  map_add' x y := by
    apply Finsupp.ext; intro p
    simp [Finsupp.onFinset_apply, map_add]
  map_smul' c x := by
    apply Finsupp.ext; intro p
    simp [Finsupp.onFinset_apply, map_smul]
  invFun f :=
    ⟨∑ p ∈ f.support, f p • basisElem K p.val,
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (by
        have hmem := basisElem_mem_bidegPiece K p.val
        rwa [p.prop.1, p.prop.2] at hmem)⟩
  left_inv x := by
    apply Subtype.ext
    apply (basisEquiv K).injective
    apply Finsupp.ext; intro q
    rw [map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, basisEquiv_basisElem,
      Finsupp.onFinset_apply]
    by_cases hq : q ∈ (basisEquiv K x.val).support
    · have hqab := (mem_bidegPiece_iff_basisEquiv K a b x.val).mp x.prop q hq
      rw [Finset.sum_eq_single ⟨q, hqab⟩]
      · simp
      · intro p _ hpq
        have hne : p.val ≠ q := fun he => hpq (Subtype.ext he)
        simp [hne]
      · intro hnot
        exfalso; apply hnot
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
        exact Finsupp.mem_support_iff.mp hq
    · have hz : basisEquiv K x.val q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hz]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p.val ≠ q := fun he => by
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply, he, hz] at hp
        exact hp rfl
      simp [hne]
  right_inv f := by
    apply Finsupp.ext; intro p
    change basisEquiv K (∑ q ∈ f.support, f q • basisElem K q.val) p.val = f p
    rw [map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, basisEquiv_basisElem]
    by_cases hp : p ∈ f.support
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hne : q.val ≠ p.val := fun he => hqp (Subtype.ext he)
        simp [hne]
      · intro h'; exact absurd hp h'
    · rw [Finsupp.notMem_support_iff.mp hp]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : q.val ≠ p.val := fun he => hp (Subtype.ext he ▸ hq)
      simp [hne]

omit [CharP K 2] in
theorem bidegPiece_disjoint_sum (x : B' K) {S : Finset (ℕ × ℕ)}
    (f : ℕ × ℕ → B' K) (hf : ∀ pq ∈ S, f pq ∈ bidegPiece K pq.1 pq.2)
    (hx : ∑ pq ∈ S, f pq = x) {a b : ℕ} (hab : (a, b) ∈ S) :
    bidegProj K a b x = f (a, b) := by
  rw [← hx, map_sum, Finset.sum_eq_single (a, b)]
  · exact bidegProj_eq_self K (hf (a, b) hab)
  · intro pq hpq hne
    exact bidegProj_eq_zero K (hf pq hpq) (fun h => hne (Prod.ext h.1 h.2))
  · intro h; exact absurd hab h

/-! ## Explicit dimensions and spanning sets in degrees 1 and 2 -/

/-- Explicit 4-element equivalence for bidegree `(1, 0)` basis indices. -/
private def idx10Equiv : {p : BIdx // idxA p = 1 ∧ idxB p = 0} ≃ Fin 4 where
  toFun p :=
    if p.val.1 0 = 1 then 0
    else if p.val.1 3 = 1 then 1
    else if p.val.2.val 1 = 1 then 2
    else 3
  invFun i :=
    match i with
    | 0 => ⟨(Finsupp.single 0 1, ⟨0, fun _ => Or.inl rfl⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
    | 1 => ⟨(Finsupp.single 3 1, ⟨0, fun _ => Or.inl rfl⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
    | 2 => ⟨(0, ⟨Finsupp.single (1 : ZMod 5) 1, zmod5_single_isReduced 1 1⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
          zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
    | 3 => ⟨(0, ⟨Finsupp.single (4 : ZMod 5) 1, zmod5_single_isReduced 4 1⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
          zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  left_inv p := by
    rcases p with ⟨⟨d, ⟨m, hm⟩⟩, ha, hb⟩
    simp only [idxA, idxB, sDegA, sDegB, bDegA, bDegB] at ha hb
    apply Subtype.ext; apply Prod.ext
    · dsimp only; split_ifs <;>
        (ext j; fin_cases j <;> simp <;> omega)
    · apply Subtype.ext; dsimp only; split_ifs <;>
        (ext j; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          simp [zmod5_single_apply_val,
            zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4] <;> omega)
  right_inv i := by
    fin_cases i <;> simp [zmod5_single_apply_val, zmod5_val_1, zmod5_val_4]

/-- Explicit 5-element equivalence for bidegree `(0, 1)` basis indices. -/
private def idx01Equiv : {p : BIdx // idxA p = 0 ∧ idxB p = 1} ≃ Fin 5 where
  toFun p :=
    if p.val.1 1 = 1 then 0
    else if p.val.1 2 = 1 then 1
    else if p.val.2.val 0 = 1 then 2
    else if p.val.2.val 2 = 1 then 3
    else 4
  invFun i :=
    match i with
    | 0 => ⟨(Finsupp.single 1 1, ⟨0, fun _ => Or.inl rfl⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
    | 1 => ⟨(Finsupp.single 2 1, ⟨0, fun _ => Or.inl rfl⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
    | 2 => ⟨(0, ⟨Finsupp.single (0 : ZMod 5) 1, zmod5_single_isReduced 0 1⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
          zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
    | 3 => ⟨(0, ⟨Finsupp.single (2 : ZMod 5) 1, zmod5_single_isReduced 2 1⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
          zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
    | 4 => ⟨(0, ⟨Finsupp.single (3 : ZMod 5) 1, zmod5_single_isReduced 3 1⟩), by
        simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
          zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  left_inv p := by
    rcases p with ⟨⟨d, ⟨m, hm⟩⟩, ha, hb⟩
    simp only [idxA, idxB, sDegA, sDegB, bDegA, bDegB] at ha hb
    apply Subtype.ext; apply Prod.ext
    · dsimp only; split_ifs <;>
        (ext j; fin_cases j <;> simp <;> omega)
    · apply Subtype.ext; dsimp only; split_ifs <;>
        (ext j; rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          simp [zmod5_single_apply_val,
            zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4] <;> omega)
  right_inv i := by
    fin_cases i <;> simp [zmod5_single_apply_val, zmod5_val_2, zmod5_val_3]

private theorem fin4_eq_03 {d : Fin 4 →₀ ℕ} (h1 : d 1 = 0) (h2 : d 2 = 0) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 3 (d 3) := by
  ext j; fin_cases j <;> simp [h1, h2]

private theorem zmod5_eq_14 {m : BMon} (h0 : m 0 = 0) (h2 : m 2 = 0) (h3 : m 3 = 0) :
    m = Finsupp.single (1 : ZMod 5) (m 1) + Finsupp.single (4 : ZMod 5) (m 4) := by
  ext j
  rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h2, h3, Finsupp.add_apply, zmod5_single_apply_val,
      zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]

private def idx20To (p : {p : BIdx // idxA p = 2 ∧ idxB p = 0}) : Fin 10 :=
  let d0 := p.val.1 0; let d3 := p.val.1 3; let m1 := p.val.2.val 1
  if d0 = 2 then 0
  else if d0 = 1 ∧ d3 = 1 then 1
  else if d0 = 1 ∧ m1 = 1 then 2
  else if d0 = 1 then 3
  else if d3 = 2 then 4
  else if d3 = 1 ∧ m1 = 1 then 5
  else if d3 = 1 then 6
  else if m1 = 2 then 7
  else if m1 = 1 then 8
  else 9

private def idx20From (i : Fin 10) : {p : BIdx // idxA p = 2 ∧ idxB p = 0} :=
  match i with
  | 0 => ⟨(Finsupp.single 0 2, ⟨0, fun _ => Or.inl rfl⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
  | 1 => ⟨(Finsupp.single 0 1 + Finsupp.single 3 1, ⟨0, fun _ => Or.inl rfl⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
  | 2 => ⟨(Finsupp.single 0 1, ⟨Finsupp.single (1 : ZMod 5) 1, zmod5_single_isReduced 1 1⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 3 => ⟨(Finsupp.single 0 1, ⟨Finsupp.single (4 : ZMod 5) 1, zmod5_single_isReduced 4 1⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 4 => ⟨(Finsupp.single 3 2, ⟨0, fun _ => Or.inl rfl⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB]⟩
  | 5 => ⟨(Finsupp.single 3 1, ⟨Finsupp.single (1 : ZMod 5) 1, zmod5_single_isReduced 1 1⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 6 => ⟨(Finsupp.single 3 1, ⟨Finsupp.single (4 : ZMod 5) 1, zmod5_single_isReduced 4 1⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 7 => ⟨(0, ⟨Finsupp.single (1 : ZMod 5) 2, zmod5_single_isReduced 1 2⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 8 => ⟨(0, ⟨Finsupp.single (1 : ZMod 5) 1 + Finsupp.single (4 : ZMod 5) 1, zmod5_14_isReduced⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, Finsupp.add_apply, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩
  | 9 => ⟨(0, ⟨Finsupp.single (4 : ZMod 5) 2, zmod5_single_isReduced 4 2⟩), by
      simp [idxA, idxB, sDegA, sDegB, bDegA, bDegB, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]⟩

/-- Explicit 10-element equivalence for bidegree `(2, 0)` basis indices
(all quadratic monomials in `v₀, v₁, v₂, v₃`, since `b₁ = v₁` and `b₄ = v₂` are nonadjacent!). -/
private def idx20Equiv : {p : BIdx // idxA p = 2 ∧ idxB p = 0} ≃ Fin 10 where
  toFun := idx20To
  invFun := idx20From
  left_inv p := by
    rcases p with ⟨⟨d, ⟨m, hm⟩⟩, ha, hb⟩
    simp only [idxA, idxB, sDegA, sDegB, bDegA, bDegB] at ha hb
    have hd := fin4_eq_03 (d := d) (by omega) (by omega)
    have hm' := zmod5_eq_14 (m := m) (by omega) (by omega) (by omega)
    have hd0 : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by omega
    have hd3 : d 3 = 0 ∨ d 3 = 1 ∨ d 3 = 2 := by omega
    have hm1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by omega
    rcases hd0 with h0 | h0 | h0 <;> rcases hd3 with h3 | h3 | h3 <;>
      rcases hm1 with h1 | h1 | h1
    all_goals try omega
    all_goals
      simp only [idx20To, h0, h3, h1, ite_true, ite_false, Nat.reduceEqDiff,
        and_self, and_false, false_and]
      apply Subtype.ext; apply Prod.ext
      · dsimp only; rw [hd, h0, h3]; simp [idx20From]
      · apply Subtype.ext; dsimp only; rw [hm', h1, show m 4 = 2 - d 0 - d 3 - m 1 by omega, h0, h3, h1]
        simp [idx20From]
  right_inv i := by
    fin_cases i <;>
      simp [idx20To, idx20From, Finsupp.add_apply, zmod5_single_apply_val, zmod5_val_1, zmod5_val_4]

theorem finrank_bidegPiece_10 : Module.finrank K (bidegPiece K 1 0) = 4 := by
  let e : bidegPiece K 1 0 ≃ₗ[K] (Fin 4 → K) :=
    (bidegPieceEquiv K 1 0).trans
      ((Finsupp.domLCongr idx10Equiv).trans (Finsupp.linearEquivFunOnFinite K K (Fin 4)))
  rw [e.finrank_eq]; simp

theorem finrank_bidegPiece_01 : Module.finrank K (bidegPiece K 0 1) = 5 := by
  let e : bidegPiece K 0 1 ≃ₗ[K] (Fin 5 → K) :=
    (bidegPieceEquiv K 0 1).trans
      ((Finsupp.domLCongr idx01Equiv).trans (Finsupp.linearEquivFunOnFinite K K (Fin 5)))
  rw [e.finrank_eq]; simp

theorem finrank_bidegPiece_20 : Module.finrank K (bidegPiece K 2 0) = 10 := by
  let e : bidegPiece K 2 0 ≃ₗ[K] (Fin 10 → K) :=
    (bidegPieceEquiv K 2 0).trans
      ((Finsupp.domLCongr idx20Equiv).trans (Finsupp.linearEquivFunOnFinite K K (Fin 10)))
  rw [e.finrank_eq]; simp

omit [CharP K 2] in
theorem degPiece_two_eq_sup :
    degPiece K 2 = bidegPiece K 2 0 ⊔ bidegPiece K 0 1 := by
  apply le_antisymm
  · rw [degPiece]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    have hcases : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_sup_left
    · exact le_sup_right
  · refine sup_le ?_ ?_
    · exact le_iSup_of_le 2 (le_iSup_of_le 0 (le_iSup_of_le (by omega) le_rfl))
    · exact le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le (by omega) le_rfl))

omit [CharP K 2] in
theorem bidegPiece_disjoint {a₁ b₁ a₂ b₂ : ℕ} (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    Disjoint (bidegPiece K a₁ b₁) (bidegPiece K a₂ b₂) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  have h1 := bidegProj_eq_self K hx1
  have h2 := bidegProj_eq_zero K hx2 (by
    intro h
    rcases hne with h' | h'
    · exact h' h.1.symm
    · exact h' h.2.symm)
  rw [← h1, h2]

theorem finrank_degPiece_2 : Module.finrank K (degPiece K 2) = 15 := by
  rw [degPiece_two_eq_sup]
  have hfin1 : Module.Finite K (bidegPiece K 2 0) :=
    Module.Finite.equiv ((bidegPieceEquiv K 2 0).trans
      ((Finsupp.domLCongr idx20Equiv).trans (Finsupp.linearEquivFunOnFinite K K (Fin 10)))).symm
  have hfin2 : Module.Finite K (bidegPiece K 0 1) :=
    Module.Finite.equiv ((bidegPieceEquiv K 0 1).trans
      ((Finsupp.domLCongr idx01Equiv).trans (Finsupp.linearEquivFunOnFinite K K (Fin 5)))).symm
  have hdisj : Disjoint (bidegPiece K 2 0) (bidegPiece K 0 1) :=
    bidegPiece_disjoint K (Or.inl (by decide))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (bidegPiece K 2 0) (bidegPiece K 0 1)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_bidegPiece_20, finrank_bidegPiece_01] at h
  exact h

/-- `bidegPiece K 2 0` is spanned by the 10 products `vB i * vB j`. -/
theorem bidegPiece_20_eq_span_vv :
    bidegPiece K 2 0 = Submodule.span K {x : B' K | ∃ i j : Fin 4, x = vB K i * vB K j} := by
  apply le_antisymm
  · intro x hx
    rw [basis_expansion K x]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    have hab := (mem_bidegPiece_iff_basisEquiv K 2 0 x).mp hx p hp
    have hp_eq : p = (idx20Equiv.symm (idx20Equiv ⟨p, hab⟩)).val :=
      (congrArg Subtype.val (idx20Equiv.symm_apply_apply ⟨p, hab⟩)).symm
    rw [hp_eq, basisElem_eq]
    generalize idx20Equiv ⟨p, hab⟩ = i
    have hs0 : sPolyToB' K (X 0) = vB K 0 := MvPolynomial.aeval_X _ 0
    have hs3 : sPolyToB' K (X 3) = vB K 3 := MvPolynomial.aeval_X _ 3
    have hb1 : ofPent K (pentMk K (X (1 : ZMod 5))) = vB K 1 := MvPolynomial.eval₂Hom_X' _ _ 1
    have hb4 : ofPent K (pentMk K (X (4 : ZMod 5))) = vB K 2 := MvPolynomial.eval₂Hom_X' _ _ 4
    have hmul_mon (a b : Fin 4) :
        (monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : K) : SPoly K) = X a * X b := by
      change _ = monomial (Finsupp.single a 1) 1 * monomial (Finsupp.single b 1) 1
      rw [monomial_mul_monomial, mul_one]
    have hsq_mon (a : Fin 4) :
        (monomial (Finsupp.single a 2) (1 : K) : SPoly K) = X a * X a := by
      rw [← pow_two, X_pow_eq_monomial]
    have hsq_b (j : ZMod 5) :
        (monomial (Finsupp.single j 2) (1 : SPoly K) : PentPoly K) = X j * X j := by
      rw [← pow_two, X_pow_eq_monomial]
    have hmul_b (a b : ZMod 5) :
        (monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : SPoly K) : PentPoly K) =
          X a * X b := by
      change _ = monomial (Finsupp.single a 1) 1 * monomial (Finsupp.single b 1) 1
      rw [monomial_mul_monomial, mul_one]
    fin_cases i
    · change sPolyToB' K (monomial (Finsupp.single 0 2) 1) * ofPent K (bMonPent K 0) ∈ _
      rw [hsq_mon, map_mul, hs0, bMonPent, monomial_zero']
      simp only [map_one, mul_one]; exact Submodule.subset_span ⟨0, 0, rfl⟩
    · change sPolyToB' K (monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1) *
        ofPent K (bMonPent K 0) ∈ _
      rw [hmul_mon, map_mul, hs0, hs3, bMonPent, monomial_zero']
      simp only [map_one, mul_one]; exact Submodule.subset_span ⟨0, 3, rfl⟩
    · change sPolyToB' K (X 0) * ofPent K (pentMk K (X (1 : ZMod 5))) ∈ _
      rw [hs0, hb1]; exact Submodule.subset_span ⟨0, 1, rfl⟩
    · change sPolyToB' K (X 0) * ofPent K (pentMk K (X (4 : ZMod 5))) ∈ _
      rw [hs0, hb4]; exact Submodule.subset_span ⟨0, 2, rfl⟩
    · change sPolyToB' K (monomial (Finsupp.single 3 2) 1) * ofPent K (bMonPent K 0) ∈ _
      rw [hsq_mon, map_mul, hs3, bMonPent, monomial_zero']
      simp only [map_one, mul_one]; exact Submodule.subset_span ⟨3, 3, rfl⟩
    · change sPolyToB' K (X 3) * ofPent K (pentMk K (X (1 : ZMod 5))) ∈ _
      rw [hs3, hb1]; exact Submodule.subset_span ⟨3, 1, rfl⟩
    · change sPolyToB' K (X 3) * ofPent K (pentMk K (X (4 : ZMod 5))) ∈ _
      rw [hs3, hb4]; exact Submodule.subset_span ⟨3, 2, rfl⟩
    · change sPolyToB' K (monomial 0 1) * ofPent K (bMonPent K (Finsupp.single 1 2)) ∈ _
      rw [monomial_zero', bMonPent, hsq_b]
      simp only [map_one, one_mul, map_mul, hb1]; exact Submodule.subset_span ⟨1, 1, rfl⟩
    · change sPolyToB' K (monomial 0 1) *
        ofPent K (bMonPent K (Finsupp.single 1 1 + Finsupp.single 4 1)) ∈ _
      rw [monomial_zero', bMonPent, hmul_b]
      simp only [map_one, one_mul, map_mul, hb1, hb4]; exact Submodule.subset_span ⟨1, 2, rfl⟩
    · change sPolyToB' K (monomial 0 1) * ofPent K (bMonPent K (Finsupp.single 4 2)) ∈ _
      rw [monomial_zero', bMonPent, hsq_b]
      simp only [map_one, one_mul, map_mul, hb4]; exact Submodule.subset_span ⟨2, 2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    show vB K i * vB K j ∈ bidegPiece K 2 0
    simpa only [Nat.reduceAdd] using bidegPiece_mul K (vB_mem_bidegPiece K i) (vB_mem_bidegPiece K j)

/-- `bidegPiece K 0 1` is spanned by the five independent generators `pB`. -/
theorem bidegPiece_01_eq_span_p :
    bidegPiece K 0 1 = Submodule.span K {pB K 0 1, pB K 0 2, pB K 0 3, pB K 1 2, pB K 1 3} := by
  apply le_antisymm
  · intro x hx
    rw [basis_expansion K x]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    have hab := (mem_bidegPiece_iff_basisEquiv K 0 1 x).mp hx p hp
    have hp_eq : p = (idx01Equiv.symm (idx01Equiv ⟨p, hab⟩)).val :=
      (congrArg Subtype.val (idx01Equiv.symm_apply_apply ⟨p, hab⟩)).symm
    rw [hp_eq, basisElem_eq]
    generalize idx01Equiv ⟨p, hab⟩ = i
    have hs1 : sPolyToB' K (X 1) = pB K 0 1 := MvPolynomial.aeval_X _ 1
    have hs2 : sPolyToB' K (X 2) = pB K 1 2 := MvPolynomial.aeval_X _ 2
    have hb0 : ofPent K (pentMk K (X (0 : ZMod 5))) = pB K 0 3 := MvPolynomial.eval₂Hom_X' _ _ 0
    have hb2 : ofPent K (pentMk K (X (2 : ZMod 5))) = pB K 0 2 := MvPolynomial.eval₂Hom_X' _ _ 2
    have hb3 : ofPent K (pentMk K (X (3 : ZMod 5))) = pB K 1 3 := MvPolynomial.eval₂Hom_X' _ _ 3
    fin_cases i
    · change sPolyToB' K (X 1) * ofPent K (bMonPent K 0) ∈ _
      rw [hs1, bMonPent, monomial_zero']
      simp only [map_one, mul_one]; exact Submodule.subset_span (by simp)
    · change sPolyToB' K (X 2) * ofPent K (bMonPent K 0) ∈ _
      rw [hs2, bMonPent, monomial_zero']
      simp only [map_one, mul_one]; exact Submodule.subset_span (by simp)
    · change sPolyToB' K (monomial 0 1) * ofPent K (pentMk K (X (0 : ZMod 5))) ∈ _
      rw [monomial_zero']; simp only [map_one, one_mul, hb0]
      exact Submodule.subset_span (by simp)
    · change sPolyToB' K (monomial 0 1) * ofPent K (pentMk K (X (2 : ZMod 5))) ∈ _
      rw [monomial_zero']; simp only [map_one, one_mul, hb2]
      exact Submodule.subset_span (by simp)
    · change sPolyToB' K (monomial 0 1) * ofPent K (pentMk K (X (3 : ZMod 5))) ∈ _
      rw [monomial_zero']; simp only [map_one, one_mul, hb3]
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact pB_mem_bidegPiece K 0 1
    · exact pB_mem_bidegPiece K 0 2
    · exact pB_mem_bidegPiece K 0 3
    · exact pB_mem_bidegPiece K 1 2
    · exact pB_mem_bidegPiece K 1 3

/-! ## Scalar extension `baseChangeB' : B' K →ₐ[K] B' L` -/

section BaseChange
variable (L : Type) [Field L] [CharP L 2] [Algebra K L]

/-- Canonical `K`-algebra map `B' K →ₐ[K] B' L` induced by `K → L`. -/
def baseChangeB' : B' K →ₐ[K] B' L :=
  liftB' K (vB L) (pB L) (pB_01_add_23 L)
    (B'_cubic_012 L) (B'_cubic_013 L) (B'_cubic_023 L) (B'_cubic_123 L) (B'_quartic L)

omit [CharP K 2] [CharP L 2] in
theorem baseChangeB'_vB (i : Fin 4) : baseChangeB' K L (vB K i) = vB L i :=
  liftB'_vB K _ _ _ _ _ _ _ _ i

omit [CharP K 2] [CharP L 2] in
theorem baseChangeB'_pB (i j : Fin 4) : baseChangeB' K L (pB K i j) = pB L i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact liftB'_pB K _ _ _ _ _ _ _ _ hlt
  · rw [pB_diag, pB_diag, map_zero]
  · rw [pB_symm K i j, pB_symm L i j]; exact liftB'_pB K _ _ _ _ _ _ _ _ hgt

theorem baseChangeB'_basisElem (p : BIdx) :
    baseChangeB' K L (basisElem K p) = basisElem L p := by
  rw [basisElem_eq, basisElem_eq, map_mul]
  congr 1
  · rw [sPoly_monomial_eq K p.1, sPoly_monomial_eq L p.1]
    simp only [map_mul, map_pow]
    have h0 (R : Type) [Field R] [CharP R 2] : sPolyToB' R (X 0) = vB R 0 := MvPolynomial.aeval_X _ 0
    have h1 (R : Type) [Field R] [CharP R 2] : sPolyToB' R (X 1) = pB R 0 1 := MvPolynomial.aeval_X _ 1
    have h2 (R : Type) [Field R] [CharP R 2] : sPolyToB' R (X 2) = pB R 1 2 := MvPolynomial.aeval_X _ 2
    have h3 (R : Type) [Field R] [CharP R 2] : sPolyToB' R (X 3) = vB R 3 := MvPolynomial.aeval_X _ 3
    rw [h0 K, h1 K, h2 K, h3 K, h0 L, h1 L, h2 L, h3 L,
      baseChangeB'_vB, baseChangeB'_pB, baseChangeB'_pB, baseChangeB'_vB]
  · rw [bMonPent, bMonPent, bMon_monomial_eq K p.2.val, bMon_monomial_eq L p.2.val]
    simp only [map_mul, map_pow]
    have hb0 (R : Type) [Field R] [CharP R 2] : ofPent R (pentMk R (X (0 : ZMod 5))) = pB R 0 3 :=
      MvPolynomial.eval₂Hom_X' _ _ 0
    have hb1 (R : Type) [Field R] [CharP R 2] : ofPent R (pentMk R (X (1 : ZMod 5))) = vB R 1 :=
      MvPolynomial.eval₂Hom_X' _ _ 1
    have hb2 (R : Type) [Field R] [CharP R 2] : ofPent R (pentMk R (X (2 : ZMod 5))) = pB R 0 2 :=
      MvPolynomial.eval₂Hom_X' _ _ 2
    have hb3 (R : Type) [Field R] [CharP R 2] : ofPent R (pentMk R (X (3 : ZMod 5))) = pB R 1 3 :=
      MvPolynomial.eval₂Hom_X' _ _ 3
    have hb4 (R : Type) [Field R] [CharP R 2] : ofPent R (pentMk R (X (4 : ZMod 5))) = vB R 2 :=
      MvPolynomial.eval₂Hom_X' _ _ 4
    rw [hb0 K, hb1 K, hb2 K, hb3 K, hb4 K, hb0 L, hb1 L, hb2 L, hb3 L, hb4 L,
      baseChangeB'_pB, baseChangeB'_vB, baseChangeB'_pB, baseChangeB'_pB, baseChangeB'_vB]

theorem basisEquiv_baseChangeB' (x : B' K) (p : BIdx) :
    basisEquiv L (baseChangeB' K L x) p = algebraMap K L (basisEquiv K x p) := by
  conv_lhs => rw [basis_expansion K x]
  rw [map_sum, map_sum, finsupp_sum_apply]
  have hterm (q : BIdx) :
      basisEquiv L (baseChangeB' K L ((basisEquiv K x q) • basisElem K q)) p =
        if q = p then algebraMap K L (basisEquiv K x q) else 0 := by
    rw [AlgHom.map_smul_of_tower, baseChangeB'_basisElem,
      ← algebraMap_smul L (basisEquiv K x q) (basisElem L q),
      map_smul, Finsupp.smul_apply, smul_eq_mul, basisEquiv_basisElem]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hp : p ∈ (basisEquiv K x).support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h'; exact absurd hp h'
  · rw [Finsupp.notMem_support_iff.mp hp, map_zero]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun he => hp (he ▸ hq)
    simp [hqp]

theorem baseChangeB'_injective : Function.Injective (baseChangeB' K L) := by
  intro x y hxy
  apply (basisEquiv K).injective
  apply Finsupp.ext; intro p
  apply (algebraMap K L).injective
  rw [← basisEquiv_baseChangeB' K L x p, ← basisEquiv_baseChangeB' K L y p, hxy]

/-- `K`-linear retraction `B' L →ₗ[K] B' K` induced by a `K`-linear functional `π : L →ₗ[K] K`. -/
def retractB' (π : L →ₗ[K] K) : B' L →ₗ[K] B' K :=
  (basisEquiv K).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap π).comp ((basisEquiv L).toLinearMap.restrictScalars K))

theorem retractB'_basisElem (π : L →ₗ[K] K) (hπ : π 1 = 1) (p : BIdx) :
    retractB' K L π (basisElem L p) = basisElem K p := by
  change (basisEquiv K).symm (Finsupp.mapRange π (map_zero π) (basisEquiv L (basisElem L p))) =
    basisElem K p
  rw [basisElem, basisElem, LinearEquiv.apply_symm_apply, Finsupp.mapRange_single, hπ]

theorem retractB'_smul_basisElem (π : L →ₗ[K] K) (c : L) (p : BIdx) :
    retractB' K L π (c • basisElem L p) = π c • basisElem K p := by
  change (basisEquiv K).symm
      (Finsupp.mapRange π (map_zero π) (basisEquiv L (c • basisElem L p))) =
    π c • basisElem K p
  rw [map_smul, basisElem, basisElem, LinearEquiv.apply_symm_apply, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.mapRange_single, ← map_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem retractB'_baseChangeB' (π : L →ₗ[K] K) (hπ : π 1 = 1) (x : B' K) :
    retractB' K L π (baseChangeB' K L x) = x := by
  apply (basisEquiv K).injective
  apply Finsupp.ext; intro p
  rw [retractB', LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  change π (basisEquiv L (baseChangeB' K L x) p) = basisEquiv K x p
  rw [basisEquiv_baseChangeB', show algebraMap K L (basisEquiv K x p) = basisEquiv K x p • (1 : L) by
    rw [Algebra.smul_def, mul_one], map_smul, hπ, smul_eq_mul, mul_one]

end BaseChange

end Basis

end
end CharTwo.Sp4
