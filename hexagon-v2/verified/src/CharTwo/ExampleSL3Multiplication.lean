import CharTwo.ExampleSL3Dimensions
import CharTwo.DegreeTheorem
import CharTwo.CharacterSeries
import CharTwo.SymbolParityAction

/-! # Multiplication on `H*(SL₃, k)` and dimensions of `H⁰(a(ω₁ + ω₂))` (Example `ex:sl3`)

Combining the defect calculation `f = 0` (`ExampleSL3Roots`), normality of the restricted
nullcone `Cone ≃ₐ[K] Diag` (`ExampleSL3Cone`), and `cor:squares` (`DegreeTheorem`), we prove:
- `((group K).coneAction (reductive K).smooth).firstInvariants = squares K (group K).Cone`
  and `(group K).evalH.range = squares K (group K).Cone` (`H_{SL₃} = k[N_{SL₃}]²`),
- `squares K (group K).Cone` is generated in degree `2` by the squared matrix entries `z_{ij}²`,
- graded `K`-algebra isomorphisms `Untwist K (group K).FirstExt ≃ₐ[K] Diag K` and
  `Untwist K (group K).H ≃ₐ[K] Diag K` sending degree `2a` onto `DiagPiece K a`,
- `Module.finrank K ((stdData K).nabla (a • (ω₁ + ω₂))) = (a + 1) ^ 3` via Theorem B,
- odd cohomology vanishes: `(group K).Hq (2 * a + 1) = ⊥` and `(group K).FirstExtq (2 * a + 1) = ⊥`.
-/

namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false

open AffineGroup AffineGroup.AlgebraAction MvPolynomial

variable (K : Type) [Field K] [CharP K 2]

/-! ## Squaring and bidegrees in `R6 K` and `(group K).Cone` -/

private theorem projBideg_sq (p q : ℕ) (f : P6 K) :
    projBideg K (2 * p) (2 * q) (f ^ 2) = (projBideg K p q f) ^ 2 := by
  have h2 : CharP (P6 K) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (P6 K)) 2 (by decide)
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [AffineGroup.add_sq K, map_add, h₁, h₂, map_add, AffineGroup.add_sq K]
  | monomial d c =>
    rw [pow_two, monomial_mul_monomial, projBideg_monomial, projBideg_monomial,
      xDeg_add, yDeg_add]
    have hiff : (xDeg d + xDeg d = 2 * p ∧ yDeg d + yDeg d = 2 * q) ↔
        (xDeg d = p ∧ yDeg d = q) := by omega
    by_cases h : xDeg d = p ∧ yDeg d = q
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, pow_two, monomial_mul_monomial]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, zero_pow (by decide)]

private theorem rProjBideg_sq (p q : ℕ) (r : R6 K) :
    rProjBideg K (2 * p) (2 * q) (r ^ 2) = (rProjBideg K p q r) ^ 2 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) r
  rw [← map_pow, rProjBideg_mk, rProjBideg_mk, ← map_pow, projBideg_sq]

omit [CharP K 2] in
private theorem rProjBideg_comp_ne {p₁ q₁ p₂ q₂ : ℕ} (hne : p₁ ≠ p₂ ∨ q₁ ≠ q₂) (r : R6 K) :
    rProjBideg K p₁ q₁ (rProjBideg K p₂ q₂ r) = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) r
  rw [rProjBideg_mk, rProjBideg_mk]
  have h0 : projBideg K p₁ q₁ (projBideg K p₂ q₂ f) = 0 := by
    induction f using MvPolynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | monomial d c =>
      rw [projBideg_monomial]
      split_ifs with h
      · rw [projBideg_monomial, ite_eq_right (by omega)]
      · rw [map_zero]
  rw [h0, map_zero]

private theorem r_sq_mem_RPiece_iff (a : ℕ) (r : R6 K) :
    r ^ 2 ∈ RPiece K (2 * a) (2 * a) ↔ r ∈ RPiece K a a := by
  have hmem (p q : ℕ) (x : R6 K) : x ∈ RPiece K p q ↔ rProjBideg K p q x = x := by
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) y
      rw [rProjBideg_mk, rProjBideg_mk]
      congr 1
      exact (mem_P6Piece_iff K p q _).mp ⟨g, rfl⟩
    · intro hx; exact ⟨x, hx⟩
  rw [hmem, hmem]
  constructor
  · intro hsq
    have hkill : ∀ p q : ℕ, (p ≠ a ∨ q ≠ a) → rProjBideg K p q r = 0 := by
      intro p q hpq
      have h1 : (rProjBideg K p q r) ^ 2 = 0 := by
        rw [← rProjBideg_sq, ← hsq]
        exact rProjBideg_comp_ne K (by omega) (r ^ 2)
      exact eq_zero_of_pow_eq_zero h1
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qIdeal K) r
    classical
    let S : Finset (ℕ × ℕ) := f.support.image fun d => (xDeg d, yDeg d)
    have hsum : f = ∑ pq ∈ S, projBideg K pq.1 pq.2 f := by
      conv_lhs => rw [f.as_sum]
      conv_rhs =>
        rw [Finset.sum_congr rfl fun pq _ => by rw [f.as_sum, map_sum]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_eq_single (xDeg d, yDeg d)]
      · rw [projBideg_monomial, ite_eq_left ⟨rfl, rfl⟩]
      · intro pq _ hpq
        have hne : ¬ (xDeg d = pq.1 ∧ yDeg d = pq.2) := fun ⟨h1, h2⟩ =>
          hpq (Prod.ext h1.symm h2.symm)
        rw [projBideg_monomial, ite_eq_right hne]
      · intro hnot
        exact absurd (Finset.mem_image_of_mem (fun d => (xDeg d, yDeg d)) hd) hnot
    conv_rhs => rw [hsum, map_sum]
    by_cases ha : (a, a) ∈ S
    · rw [Finset.sum_eq_single (a, a)]
      · exact rProjBideg_mk K a a f
      · intro pq _ hpq
        rw [← rProjBideg_mk]
        exact hkill pq.1 pq.2 (by
          by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2))
      · intro h; exact absurd ha h
    · have hzero : projBideg K a a f = 0 := by
        rw [f.as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hne : ¬ (xDeg d = a ∧ yDeg d = a) := fun ⟨h1, h2⟩ => by
          have hm := Finset.mem_image_of_mem (fun d => (xDeg d, yDeg d)) hd
          rw [h1, h2] at hm
          exact ha hm
        rw [projBideg_monomial, ite_eq_right hne]
      rw [rProjBideg_mk, hzero, map_zero]
      symm
      refine Finset.sum_eq_zero fun pq hpq => ?_
      rw [← rProjBideg_mk]
      exact hkill pq.1 pq.2 (by
        by_contra h; push Not at h
        have heq : pq = (a, a) := Prod.ext h.1 h.2
        exact ha (heq ▸ hpq))
  · intro hr
    rw [rProjBideg_sq, hr]

theorem sq_mem_coneDegree_iff (a : ℕ) (c : (group K).Cone) :
    c ^ 2 ∈ (group K).coneDegree (2 * a) ↔ c ∈ (group K).coneDegree a := by
  rw [← coneIso_graded, ← coneIso_graded, map_pow]
  exact r_sq_mem_RPiece_iff K a (coneIso K c).val

/-! ## Application of `cor:squares` (`H_{SL₃} = k[N_{SL₃}]²`) -/

section AlgClosed
variable [IsAlgClosed K]

theorem firstInvariants_eq_squares :
    ((group K).coneAction (reductive K).smooth).firstInvariants = squares K (group K).Cone := by
  have hdeg := (stdData K).degrees (reductive K)
  obtain ⟨r⟩ := hdeg.existence
  obtain ⟨_, _, _, _, _, _, _, hsmooth_iff, _, hlocus_iff, _⟩ :=
    hdeg.both r (r.negative (reductive K))
  have hlocus := hlocus_iff.mpr ⟨hsmooth_iff.mpr (stdData_f K), cone_normal K⟩
  apply Subalgebra.ext
  intro b
  rw [CharTwo.mem_squares_iff]
  have hmem : b ∈ ((group K).coneAction (reductive K).smooth).firstInvariants ↔
      b ∈ (↑(OrbitRow.middle (Y := (group K).coneAction (reductive K).smooth)
        (reductive K).extEvaluation.toAlgHom).range : Set (group K).Cone) := by
    constructor
    · intro hb
      obtain ⟨x, hx⟩ := (reductive K).extEvaluation.surjective ⟨b, hb⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, rfl⟩
      exact ((reductive K).extEvaluation x).prop
  rw [hmem, hlocus]
  rfl

theorem evalH_range_eq_squares :
    (group K).evalH.range = squares K (group K).Cone := by
  rw [← firstInvariants_eq_squares K]
  apply Subalgebra.ext
  intro b
  constructor
  · rintro ⟨x, rfl⟩
    exact ((group K).evalHFirst (reductive K).smooth x).prop
  · intro hb
    obtain ⟨y, hy⟩ := (reductive K).extEvaluation.surjective ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := (group K).barExt.surjective y
    rw [(reductive K).extEvaluation_bar] at hy
    exact ⟨x, congrArg Subtype.val hy⟩

theorem evalH_range_as_set :
    (↑(group K).evalH.range : Set (group K).Cone) = {b | ∃ a : (group K).Cone, a ^ 2 = b} := by
  ext b
  change b ∈ (group K).evalH.range ↔ _
  rw [evalH_range_eq_squares, CharTwo.mem_squares_iff]
  rfl

omit [IsAlgClosed K] in
theorem coneEntry_sq_mem_coneDegree (i j : Fin 3) :
    coneEntry K i j ^ 2 ∈ (group K).coneDegree 2 := by
  have h1 : coneEntry K i j ∈ (group K).coneDegree 1 :=
    ⟨Z K i j, (mem_homogeneousSubmodule _ _).mpr
      ((group K).model.linear_hom ((group K).jetCovector (entry K i j))), rfl⟩
  exact (sq_mem_coneDegree_iff K 1 (coneEntry K i j)).mpr h1

theorem squares_cone_eq_adjoin_entries :
    squares K (group K).Cone =
      Algebra.adjoin K (Set.range fun p : Fin 3 × Fin 3 => coneEntry K p.1 p.2 ^ 2) := by
  apply le_antisymm
  · intro b hb
    obtain ⟨a, rfl⟩ := (CharTwo.mem_squares_iff b).mp hb
    have hgen : ∀ x : (group K).Cone,
        x ∈ Algebra.adjoin K (Set.range fun p : Fin 3 × Fin 3 => coneEntry K p.1 p.2) := by
      intro x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
      obtain ⟨p, rfl⟩ := (cotangent K).surjective q
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [show C c = algebraMap K (P8 K) c from rfl, AlgEquiv.commutes, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ c
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact Subalgebra.add_mem _ h₁ h₂
      | mul_X p t ih =>
        rw [map_mul, map_mul]
        refine Subalgebra.mul_mem _ ih ?_
        rw [show cotangent K (X t) = Z K t.val.1 t.val.2 from tangentMap_X K t]
        exact Algebra.subset_adjoin ⟨t.val, rfl⟩
    have ha := hgen a
    have h2 : CharP (group K).Cone 2 :=
      CharP.of_ringHom_of_ne_zero (algebraMap K (group K).Cone) 2 (by decide)
    clear hb
    change a ∈ Algebra.adjoin K _ at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨p, rfl⟩
    | algebraMap c =>
      rw [← map_pow]
      exact Subalgebra.algebraMap_mem _ (c ^ 2)
    | add x y _ _ hx hy =>
      rw [AffineGroup.add_sq K]
      exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [mul_pow]
      exact Subalgebra.mul_mem _ hx hy
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨p, rfl⟩
    exact sq_mem K (coneEntry K p.1 p.2)

/-! ## Graded `K`-algebra isomorphisms `Untwist FirstExt ≃ₐ[K] Diag` and `Untwist H ≃ₐ[K] Diag` -/

/-- Squaring gives a `K`-algebra isomorphism `Cone ≃ₐ[K] Untwist K (squares K Cone)`. -/
def coneToUntwistSquares : (group K).Cone ≃ₐ[K] Untwist K (squares K (group K).Cone) := by
  have h2 : CharP (group K).Cone 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (group K).Cone) 2 (by decide)
  let S := squares K (group K).Cone
  let f : (group K).Cone →ₐ[K] Untwist K S :=
    { toFun := fun a => Untwist.of K S ⟨a ^ 2, sq_mem K a⟩
      map_one' := by
        change Untwist.of K S ⟨1 ^ 2, _⟩ = Untwist.of K S 1
        congr 1; apply Subtype.ext; exact one_pow 2
      map_mul' := fun a b => by
        change Untwist.of K S ⟨(a * b) ^ 2, _⟩ =
          Untwist.of K S (⟨a ^ 2, sq_mem K a⟩ * ⟨b ^ 2, sq_mem K b⟩)
        congr 1; apply Subtype.ext; exact mul_pow a b 2
      map_zero' := by
        change Untwist.of K S ⟨0 ^ 2, _⟩ = Untwist.of K S 0
        congr 1; apply Subtype.ext; exact zero_pow (by decide)
      map_add' := fun a b => by
        change Untwist.of K S ⟨(a + b) ^ 2, _⟩ =
          Untwist.of K S (⟨a ^ 2, sq_mem K a⟩ + ⟨b ^ 2, sq_mem K b⟩)
        congr 1; apply Subtype.ext; exact AffineGroup.add_sq K a b
      commutes' := fun c => by
        change Untwist.of K S ⟨(algebraMap K (group K).Cone c) ^ 2, _⟩ =
          Untwist.of K S (algebraMap K S (c ^ 2))
        congr 1; apply Subtype.ext; exact (map_pow (algebraMap K (group K).Cone) c 2).symm }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hsq : a ^ 2 = b ^ 2 := congrArg (fun z => (Untwist.val z).val) hab
    have hsub : (a - b) ^ 2 = 0 := by
      rw [CharTwo.sub_eq_add, AffineGroup.add_sq K, hsq, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  · intro y
    obtain ⟨a, ha⟩ := (CharTwo.mem_squares_iff (Untwist.val y).val).mp (Untwist.val y).prop
    refine ⟨a, ?_⟩
    apply (Untwist.of K S).symm.injective
    apply Subtype.ext
    exact ha

/-- The graded `K`-algebra isomorphism `Untwist K FirstExt ≃ₐ[K] (group K).Cone`. -/
def extUntwistCone : Untwist K (group K).FirstExt ≃ₐ[K] (group K).Cone :=
  let e1 : (group K).FirstExt ≃ₐ[K] squares K (group K).Cone :=
    (reductive K).extEvaluation.trans (Subalgebra.equivOfEq _ _ (firstInvariants_eq_squares K))
  (Untwist.equiv e1).trans (coneToUntwistSquares K).symm

theorem extUntwistCone_sq (x : (group K).FirstExt) :
    (extUntwistCone K (Untwist.of K _ x)) ^ 2 = ((reductive K).extEvaluation x).val := by
  let e1 : (group K).FirstExt ≃ₐ[K] squares K (group K).Cone :=
    (reductive K).extEvaluation.trans (Subalgebra.equivOfEq _ _ (firstInvariants_eq_squares K))
  have h := (coneToUntwistSquares K).apply_symm_apply (Untwist.equiv e1 (Untwist.of K _ x))
  exact congrArg (fun z => (Untwist.val z).val) h

theorem extUntwistCone_graded (a : ℕ) (x : Untwist K (group K).FirstExt) :
    extUntwistCone K x ∈ (group K).coneDegree a ↔ x ∈ Untwist.sub ((group K).FirstExtq (2 * a)) := by
  let y : (group K).FirstExt := Untwist.val x
  have h1 : extUntwistCone K (Untwist.of K (group K).FirstExt y) ∈ (group K).coneDegree a ↔
      (extUntwistCone K (Untwist.of K (group K).FirstExt y)) ^ 2 ∈ (group K).coneDegree (2 * a) :=
    (sq_mem_coneDegree_iff K a _).symm
  have h2 : (extUntwistCone K (Untwist.of K (group K).FirstExt y)) ^ 2 =
      ((reductive K).extEvaluation y).val :=
    extUntwistCone_sq K y
  have h3 : ((reductive K).extEvaluation y).val ∈ (group K).coneDegree (2 * a) ↔
      y ∈ (group K).FirstExtq (2 * a) :=
    (reductive K).extEvaluation_degree (2 * a) y
  exact h1.trans (by rw [h2]; exact h3)

/-- Graded `K`-algebra isomorphism identifying multiplication on `Untwist FirstExt` with `Diag`. -/
def extUntwistDiag : Untwist K (group K).FirstExt ≃ₐ[K] Diag K :=
  (extUntwistCone K).trans (coneIso K)

/-- Graded `K`-algebra isomorphism identifying multiplication on `Untwist H` with `Diag`. -/
def cupUntwistDiag : Untwist K (group K).H ≃ₐ[K] Diag K :=
  (Untwist.equiv (group K).barExt).trans (extUntwistDiag K)

theorem extUntwistDiag_graded (a : ℕ) (x : Untwist K (group K).FirstExt) :
    extUntwistDiag K x ∈ DiagPiece K a ↔ x ∈ Untwist.sub ((group K).FirstExtq (2 * a)) := by
  rw [extUntwistDiag, AlgEquiv.trans_apply, coneIso_graded, extUntwistCone_graded]

theorem cupUntwistDiag_graded (a : ℕ) (x : Untwist K (group K).H) :
    cupUntwistDiag K x ∈ DiagPiece K a ↔ x ∈ Untwist.sub ((group K).Hq (2 * a)) := by
  rw [cupUntwistDiag, AlgEquiv.trans_apply, extUntwistDiag_graded]
  exact Untwist.equiv_sub (fun y => (group K).barExt_mem_iff (2 * a) y) x

theorem finrank_firstExtq_even (a : ℕ) :
    Module.finrank K (Untwist.sub ((group K).FirstExtq (2 * a))) = (a + 1) ^ 3 := by
  let e : Untwist.sub ((group K).FirstExtq (2 * a)) ≃ₗ[K] DiagPiece K a :=
    { toFun := fun x => ⟨extUntwistDiag K x.val, (extUntwistDiag_graded K a x.val).mpr x.prop⟩
      invFun := fun y => ⟨(extUntwistDiag K).symm y.val,
        (extUntwistDiag_graded K a _).mp (by rw [(extUntwistDiag K).apply_symm_apply]; exact y.prop)⟩
      left_inv := fun x => Subtype.ext ((extUntwistDiag K).symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext ((extUntwistDiag K).apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add (extUntwistDiag K) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (extUntwistDiag K) c x.val) }
  rw [e.finrank_eq, finrank_DiagPiece]

theorem finrank_Hq_even (a : ℕ) :
    Module.finrank K (Untwist.sub ((group K).Hq (2 * a))) = (a + 1) ^ 3 := by
  rw [← ((group K).untwistedDegreeEquiv (2 * a)).finrank_eq, finrank_firstExtq_even]

/-! ## Dimension of `H⁰(SL₃/B, a(ω₁ + ω₂))` via Theorem B -/

private theorem finrank_eq_sum_schemeWeight {M : Type} [AddCommGroup M] [Module K M]
    (V : (group K).Representation M) (U : Submodule K M)
    (hfin : Module.Finite K U)
    (hU : ∀ t ∈ (stdData K).weights.torus, ∀ x ∈ U, Representation.onPoints V t x ∈ U)
    (S : Finset (Lattice 2))
    (hS : ∀ μ : Lattice 2, U ⊓ (stdData K).schemeWeight V μ ≠ ⊥ → μ ∈ S) :
    Module.finrank K U =
      ∑ μ ∈ S, Module.finrank K (U ⊓ (stdData K).schemeWeight V μ : Submodule K M) := by
  let p := (stdData K).split V
  let e : U ≃ₗ[K] ∀ μ : S, (U ⊓ (stdData K).schemeWeight V μ.val : Submodule K M) :=
    { toFun := fun x μ =>
        ⟨p.proj μ.val x.val, ⟨p.proj_mem hU x.prop μ.val,
          by rw [(stdData K).schemeWeight_eq]; exact p.weight_proj μ.val x.val⟩⟩
      invFun := fun f => ⟨∑ μ : S, (f μ).val, Submodule.sum_mem _ fun μ _ => (f μ).prop.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply p.zero_of_proj
        intro ν
        rw [map_sub, map_sum]
        have hterm (μ : S) : p.proj ν (p.proj μ.val x.val) =
            if μ.val = ν then p.proj ν x.val else 0 := by
          by_cases h : μ.val = ν
          · subst h; rw [ite_eq_left rfl, p.proj_same (p.weight_proj _ _)]
          · rw [ite_eq_right h, p.proj_other (Ne.symm h) (p.weight_proj _ _)]
        by_cases hν : ν ∈ S
        · rw [Finset.sum_eq_single ⟨ν, hν⟩]
          · rw [hterm ⟨ν, hν⟩, ite_eq_left rfl, sub_self]
          · intro μ _ hμ
            rw [hterm μ, ite_eq_right (fun he => hμ (Subtype.ext he))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : ∑ μ : S, p.proj ν (p.proj μ.val x.val) = 0 :=
            Finset.sum_eq_zero fun μ _ => by
              have hne : μ.val ≠ ν := fun he => hν (he ▸ μ.prop)
              rw [hterm μ, ite_eq_right hne]
          have hbot : U ⊓ (stdData K).schemeWeight V ν = ⊥ := by
            by_contra hne; exact hν (hS ν hne)
          have hpx : p.proj ν x.val = 0 := by
            have hmem : p.proj ν x.val ∈ U ⊓ (stdData K).schemeWeight V ν :=
              ⟨p.proj_mem hU x.prop ν,
                by rw [(stdData K).schemeWeight_eq]; exact p.weight_proj ν x.val⟩
            rw [hbot] at hmem
            exact hmem
          rw [h0, hpx, sub_self]
      right_inv := fun f => by
        ext μ
        change p.proj μ.val (∑ ν : S, (f ν).val) = (f μ).val
        rw [map_sum, Finset.sum_eq_single μ]
        · have h : (f μ).val ∈ (stdData K).weights.eig V.onPoints μ.val :=
            Eq.mp (congrArg (fun W : Submodule K M => (f μ).val ∈ W)
              ((stdData K).schemeWeight_eq V μ.val)) (f μ).prop.2
          exact p.proj_same h
        · intro ν _ hν
          have h : (f ν).val ∈ (stdData K).weights.eig V.onPoints ν.val :=
            Eq.mp (congrArg (fun W : Submodule K M => (f ν).val ∈ W)
              ((stdData K).schemeWeight_eq V ν.val)) (f ν).prop.2
          exact p.proj_other (fun he => hν (Subtype.ext he.symm)) h
        · intro h; exact absurd (Finset.mem_univ _) h
      map_add' := fun x y => by ext μ; exact map_add (p.proj μ.val) x.val y.val
      map_smul' := fun c x => by ext μ; exact map_smul (p.proj μ.val) c x.val }
  have hfin_comp (μ : S) : Module.Finite K (U ⊓ (stdData K).schemeWeight V μ.val : Submodule K M) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort S
    (fun μ => Module.finrank K (U ⊓ (stdData K).schemeWeight V μ : Submodule K M))

theorem finrank_nabla (a : ℕ) :
    Module.finrank K ((stdData K).nabla (a • (ω₁ + ω₂))) = (a + 1) ^ 3 := by
  have hB := (stdData K).weights_and_degrees (reductive K)
  obtain ⟨L, hL, hform⟩ := hB.character.formula (2 * a)
  let i₀ : (stdData K).Λ := stdIndex K a
  have hL_eq : L = {i₀} := by
    ext i
    rw [Finset.mem_singleton, hL i]
    constructor
    · intro hdeg
      obtain ⟨b, hb⟩ := (stdData_mem_Λ K i.val).mp i.prop
      rw [hb, stdData_degree_multiple] at hdeg
      have hba : b = a := by omega
      apply Subtype.ext
      rw [hb, hba]
      rfl
    · rintro rfl
      exact stdData_degree_multiple K a
  have hwt (μ : Lattice 2) :
      Module.finrank K ((stdData K).extWeightSpace (reductive K) (2 * a) μ) =
        Module.finrank K ((stdData K).schemeWeight
          (Induced.rep ((group K).separating_of_smooth (reductive K).smooth)
            (stdData K).weights (a • (ω₁ + ω₂))) μ) := by
    rw [hform μ, hL_eq, Finset.sum_singleton]
    rfl
  let V₁ := ((group K).extUntwist (reductive K).smooth).rep
  let U₁ := Untwist.sub ((group K).FirstExtq (2 * a))
  have hfin₁ : Module.Finite K U₁ := hB.character.finite_degree (2 * a)
  let V₂ := Induced.rep ((group K).separating_of_smooth (reductive K).smooth)
    (stdData K).weights (a • (ω₁ + ω₂))
  have hfin₂ : Module.Finite K ((stdData K).nabla (a • (ω₁ + ω₂))) :=
    hB.character.finite_sections i₀
  have hfin₂_top : Module.Finite K (⊤ : Submodule K ((stdData K).nabla (a • (ω₁ + ω₂)))) :=
    Module.Finite.equiv (Submodule.topEquiv (R := K)).symm
  classical
  let S : Finset (Lattice 2) :=
    ((stdData K).weight_support V₁ U₁ hfin₁).toFinset ∪
    ((stdData K).weight_support V₂ ⊤ hfin₂_top).toFinset
  have h1 := finrank_eq_sum_schemeWeight K V₁ U₁ hfin₁
    (fun t _ x hx => Flag.Data.ext_parity_stable (reductive K) (2 * a) t x hx)
    S (fun μ hμ => Finset.mem_union_left _ (Set.Finite.mem_toFinset _ |>.mpr hμ))
  have h2 := finrank_eq_sum_schemeWeight K V₂ ⊤ hfin₂_top
    (fun _ _ _ _ => trivial)
    S (fun μ hμ => Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hμ))
  have htop : Module.finrank K (⊤ : Submodule K ((stdData K).nabla (a • (ω₁ + ω₂)))) =
      Module.finrank K ((stdData K).nabla (a • (ω₁ + ω₂))) := finrank_top K _
  rw [← htop, h2]
  have hsum_eq :
      ∑ μ ∈ S, Module.finrank K (⊤ ⊓ (stdData K).schemeWeight V₂ μ : Submodule K _) =
      ∑ μ ∈ S, Module.finrank K (U₁ ⊓ (stdData K).schemeWeight V₁ μ : Submodule K _) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [top_inf_eq]
    exact (hwt μ).symm
  rw [hsum_eq, ← h1]
  exact finrank_firstExtq_even K a

theorem odd_cohomology_vanish (a : ℕ) :
    (group K).Hq (2 * a + 1) = ⊥ ∧ (group K).FirstExtq (2 * a + 1) = ⊥ :=
  ⟨(odd_cohomology_vanishes K).1 (2 * a + 1) ⟨a, rfl⟩,
   (odd_cohomology_vanishes K).2 (2 * a + 1) ⟨a, rfl⟩⟩

end AlgClosed
end
end CharTwo.SL3
