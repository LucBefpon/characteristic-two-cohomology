import CharTwo.HighestCoefficients
import CharTwo.SymbolDominance
import CharTwo.HeightUpper
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Monoid algebra isomorphism `Q_B^U ≃ₐ[K] K[Λ_K]` (Proposition 10.7, part 2)

For every connected reductive group `G` over an algebraically closed field `K` of
characteristic two, every flag `F : G.Flag`, every `d : F.Data`, and every compatible
cascade choice `r : d.CascadeParameters`:

1. **`mvPolynomial_exists_sq_of_pderiv_zero`**: Over an algebraically closed field of
   characteristic two, a multivariate polynomial has all partial derivatives zero iff it is
   a square.
2. **`QBU F`** (`Q_B^U`) and **`Λ_K d`** (`P^+ ∩ ℤ K`): Every weight `χ` occurring in
   `QBU F` belongs to `Λ_K d`, has `Even (d.degree χ)`, and its weight line `QBUWeight F d χ`
   is 1-dimensional consisting of homogeneous polynomials of degree `(d.degree χ / 2).toNat`.
3. **`qbuGenerator`**: For every `χ ∈ Λ_K d`, the square-root construction via
   `eq:transverse` (`HighestTransverse.transverse`) and `borel_orbit_dense_Vminus`
   (`HighestBorel.borel_orbit_dense_Vminus`) produces the unique `q_χ ∈ QBUWeight F d χ`
   with `q_χ ^ 2 = p_χ` and `G.model.atVector r.X q_χ = 1`.
4. **`qbuEquiv`**: Evaluating at `r.X` separately in each weight gives a `K`-algebra
   isomorphism `QBU F ≃ₐ[K] AddMonoidAlgebra K (Λ_K d)`.
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice Symbol MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]

/-! ### 1. Partial derivatives, chain rule, and char-2 square roots on `MvPolynomial` -/

section MvPolyDerivatives

omit [CharP K 2] [IsAlgClosed K] in
/-- Chain rule at `t = 0` for evaluating `f : MvPolynomial ι K` along any polynomial curve
`q : ι → Polynomial K` with `x i := (q i).coeff 0` and `v i := (q i).coeff 1`. -/
theorem aeval_poly_coeff_one {ι : Type} [Fintype ι] (q : ι → Polynomial K)
    (f : MvPolynomial ι K) :
    (MvPolynomial.aeval (R := K) q f).coeff 1 =
      ∑ i : ι, (q i).coeff 1 * MvPolynomial.aeval (fun j => (q j).coeff 0) (MvPolynomial.pderiv i f) := by
  classical
  have h0 (g : MvPolynomial ι K) :
      (MvPolynomial.aeval (R := K) q g).coeff 0 = MvPolynomial.aeval (fun j => (q j).coeff 0) g := by
    have hcomp : (Polynomial.evalRingHom (0 : K)).comp (MvPolynomial.aeval (R := K) q).toRingHom =
        (MvPolynomial.aeval (R := K) (fun j => (q j).coeff 0)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [Polynomial.coeff_zero_eq_eval_zero]
      · intro i
        simp [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using RingHom.congr_fun hcomp g
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change (Polynomial.C c).coeff 1 = _
    rw [Polynomial.coeff_C_succ]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_C, map_zero, mul_zero]
  | add g h hg hh =>
    rw [map_add, Polynomial.coeff_add, hg, hh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X g j hg =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0 g, hg]
    have hp (i : ι) : MvPolynomial.pderiv i (g * X j) =
        MvPolynomial.pderiv i g * X j + g * (if i = j then 1 else 0) := by
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, mul_comm (X j)]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same, add_comm]
      · simp [hij]
    simp_rw [hp, map_add, map_mul, MvPolynomial.aeval_X, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : ι, (q i).coeff 1 * (MvPolynomial.aeval (fun j => (q j).coeff 0) (pderiv i g) * (q j).coeff 0)) =
        (∑ i : ι, (q i).coeff 1 * MvPolynomial.aeval (fun j => (q j).coeff 0) (pderiv i g)) * (q j).coeff 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : ι, (q i).coeff 1 * (MvPolynomial.aeval (fun j => (q j).coeff 0) g *
        MvPolynomial.aeval (fun j => (q j).coeff 0) (if i = j then (1 : MvPolynomial ι K) else 0))) =
        MvPolynomial.aeval (fun j => (q j).coeff 0) g * (q j).coeff 1 := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp only [ite_true, map_one, mul_one]; ring
      · intro i _ hij; simp only [hij, ite_false, map_zero, mul_zero]
    rw [h1, h2]
    ring

/-- Over an algebraically closed field of characteristic two, `f : MvPolynomial ι K` has
all partial derivatives zero iff `f` is a square. -/
theorem mvPolynomial_exists_sq_of_pderiv_zero {ι : Type} [Fintype ι] (f : MvPolynomial ι K) :
    (∀ i : ι, MvPolynomial.pderiv i f = 0) ↔ ∃ g : MvPolynomial ι K, g ^ 2 = f := by
  classical
  constructor
  · intro hder
    have heven : ∀ e ∈ f.support, ∀ i : ι, Even (e i) := by
      intro e he i
      by_cases hi0 : e i = 0
      · rw [hi0]; exact ⟨0, rfl⟩
      · have hcoeff := congrArg (fun p : MvPolynomial ι K => p.coeff (e - Finsupp.single i 1))
          (hder i)
        rw [coeff_pderiv] at hcoeff
        change f.coeff ((e - Finsupp.single i 1) + Finsupp.single i 1) *
          (((e - Finsupp.single i 1 : ι →₀ ℕ) i : K) + 1) = 0 at hcoeff
        have hadd : e - Finsupp.single i 1 + Finsupp.single i 1 = e := by
          ext j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hji : i = j
          · subst hji; simp; omega
          · simp [hji]
        rw [hadd] at hcoeff
        have hfe : f.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        have hcast : (e - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = e i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [show (((e - Finsupp.single i 1 : ι →₀ ℕ) i : K) + 1) = ((e i : ℕ) : K) by
          rw [← Nat.cast_add_one, hcast]] at hcoeff
        have hnat0 : ((e i : ℕ) : K) = 0 := (mul_eq_zero.mp hcoeff).resolve_left hfe
        have hdvd : 2 ∣ e i := (CharP.cast_eq_zero_iff K 2 (e i)).mp hnat0
        exact even_iff_two_dvd.mpr hdvd
    choose root hroot using fun e : ι →₀ ℕ =>
      IsAlgClosed.exists_pow_nat_eq (f.coeff e) (by decide : 0 < 2)
    let half (e : ι →₀ ℕ) : ι →₀ ℕ := e.mapRange (· / 2) rfl
    let g : MvPolynomial ι K := ∑ e ∈ f.support, MvPolynomial.monomial (half e) (root e)
    refine ⟨g, ?_⟩
    have hsq_sum : ∀ (S : Finset (ι →₀ ℕ)) (h : (ι →₀ ℕ) → MvPolynomial ι K),
        (∑ e ∈ S, h e) ^ 2 = ∑ e ∈ S, (h e) ^ 2 := fun S h => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AffineGroup.add_sq K, ih]
    rw [show g = _ from rfl, hsq_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [sq, MvPolynomial.monomial_mul_monomial, ← sq, hroot e]
    have hhalf_add : half e + half e = e := by
      ext i
      simp only [Finsupp.add_apply, half, Finsupp.mapRange_apply]
      obtain ⟨k, hk⟩ := heven e he i
      omega
    rw [hhalf_add]
  · rintro ⟨g, rfl⟩ i
    rw [sq, Derivation.leibniz, smul_eq_mul]
    exact CharTwo.add_self_eq_zero _

end MvPolyDerivatives

/-! ### 2. `Q_B^U`, the weight monoid `Λ_K`, and weight lines -/

section MonoidDefs

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- The subalgebra `Q_B^U = Q_B ⊓ Q^U` of `U`-fixed polynomials on `V_- = g / Lie B`. -/
def QBU (F : G.Flag) : Subalgebra K G.Q :=
  (Q_B F) ⊓ (G.adjoint.upperFixed F)

omit [IsAlgClosed K] in
theorem mem_QBU (F : G.Flag) (f : G.Q) :
    f ∈ QBU F ↔ f ∈ Q_B F ∧ f ∈ G.adjoint.upperFixed F := Iff.rfl

/-- The weight monoid `Λ_K = P^+ ∩ ℤ K` of dominant weights in the integer span of the cascade. -/
def Λ_K {F : G.Flag} (d : F.Data) : AddSubmonoid F.P where
  carrier := {χ | d.Dominant χ ∧ χ ∈ Submodule.span ℤ (d.cascade : Set F.P)}
  zero_mem' := ⟨dominant_zero d, Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨dominant_add hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mem_Λ_K {F : G.Flag} (d : F.Data) (χ : F.P) :
    χ ∈ Λ_K d ↔ d.Dominant χ ∧ χ ∈ Submodule.span ℤ (d.cascade : Set F.P) := Iff.rfl

/-- The weight-`χ` subspace `(Q_B^U)_χ` of `Q_B^U`. -/
def QBUWeight (F : G.Flag) (d : F.Data) (χ : F.P) : Submodule K G.Q :=
  (QBU F).toSubmodule ⊓ d.weight G.adjoint.rep χ

theorem mem_QBUWeight (F : G.Flag) (d : F.Data) (χ : F.P) (f : G.Q) :
    f ∈ QBUWeight F d χ ↔
      f ∈ Q_B F ∧ (∀ u ∈ F.U, G.adjoint.act u f = f) ∧
      (∀ t : TorusPoints K F.rank, G.adjoint.act (F.T.τ t) f = (character χ t : K) • f) := by
  change (f ∈ Q_B F ∧ f ∈ G.adjoint.upperFixed F) ∧ f ∈ d.weight G.adjoint.rep χ ↔ _
  rw [d.eig_iff G.adjoint.rep]
  simp only [AlgebraAction.mem_upperFixed, AlgebraAction.act_rep, and_assoc]

/-- `QBU F` is stable under `F.T`, so every weight projection preserves `QBU F`. -/
theorem QBU_proj_mem (F : G.Flag) (d : F.Data) {f : G.Q} (hf : f ∈ QBU F) (χ : F.P) :
    (d.split G.adjoint.rep).proj χ f ∈ QBU F := by
  refine ⟨?_, d.upper_proj G.adjoint ⟨f, hf.2⟩ χ⟩
  refine (d.split G.adjoint.rep).proj_mem (S := (Q_B F).toSubmodule) ?_ hf.1 χ
  rintro _ ⟨t, rfl⟩ y hy
  rw [G.adjoint.act_rep]
  exact Q_B_adjoint_mem F (torus_le_plus F ⟨t, rfl⟩) hy

/-- Restriction of a polynomial in `MvPolynomial d.roots K` to the cascade subspace `L_K`. -/
def restrictLK {F : G.Flag} (d : F.Data) : MvPolynomial d.roots K →ₐ[K] MvPolynomial d.cascade K :=
  MvPolynomial.aeval fun i : d.roots =>
    if h : i.val ∈ d.cascade then MvPolynomial.X ⟨i.val, h⟩ else 0

end MonoidDefs

section MonoidAlgebra

variable [Algebra.FiniteType K A] {G : AffineGroup K A}
  (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

/-- `QBU F` is stable under taking homogeneous components. -/
theorem QBU_homogeneousComponent_mem (m : ℕ) {f : G.Q} (hf : f ∈ QBU F) :
    MvPolynomial.homogeneousComponent m f ∈ QBU F := by
  refine ⟨Q_B_homogeneousComponent_mem red F hf.1 m, fun u hu => ?_⟩
  have hhom (n : ℕ) :
      G.adjoint.act u (MvPolynomial.homogeneousComponent n f) ∈
        MvPolynomial.homogeneousSubmodule G.Index K n := by
    rw [G.adjoint.act_apply]
    exact G.adjoint_graded red.smooth (MvPolynomial.homogeneousComponent_mem n f) (G.pointDual u)
  have hsum : G.adjoint.act u f =
      ∑ n ∈ Finset.range (f.totalDegree + 1),
        G.adjoint.act u (MvPolynomial.homogeneousComponent n f) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [map_sum]
  have hf_eq := hf.2 u hu
  rw [hsum] at hf_eq
  have hcomp := congrArg (MvPolynomial.homogeneousComponent m) hf_eq
  rw [map_sum] at hcomp
  by_cases hm : m ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem m hm] at hcomp
    · rw [MvPolynomial.homogeneousComponent_of_mem (hhom m), ite_eq_left rfl] at hcomp
      exact hcomp
    · intro n _ hnm
      rw [MvPolynomial.homogeneousComponent_of_mem (hhom n), ite_eq_right (Ne.symm hnm)]
  · have hm_gt : f.totalDegree < m := by
      rw [Finset.mem_range] at hm; omega
    have h0 : MvPolynomial.homogeneousComponent m f = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero m f hm_gt
    rw [h0, map_zero]

/-- Any `f ∈ QBUWeight F d χ` vanishing at `r.X` is zero. -/
theorem qbu_unique_of_at_X (r : d.CascadeParameters) {χ : F.P} {f : G.Q}
    (hf : f ∈ QBUWeight F d χ) (h0 : G.model.atVector r.X f = 0) : f = 0 := by
  obtain ⟨hfB, hfU, hfT⟩ := (mem_QBUWeight F d χ f).mp hf
  have hE : d.NegativeVectors r.E := (r.formulas red).nonzero
  refine borel_orbit_dense_Vminus red F d hE hfB fun b hb => ?_
  rw [(d.halves red).1, F.T.half_mem] at hb
  obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := hb
  have huU : u ∈ F.U := ⟨(d.halves red).1.symm ▸ F.T.rising_half d.twiceRho hu,
    F.T.rising_unipotent hu⟩
  have hact_b : G.adjoint.act (F.T.τ t * u)⁻¹ f = (character χ t⁻¹ : K) • f := by
    rw [mul_inv_rev, G.adjoint.act_mul, AlgHom.comp_apply, ← map_inv, hfT t⁻¹,
      map_smul, hfU u⁻¹ (unipotents_inv huU)]
  have hev : G.model.atVector (localAd (F.T.τ t * u) r.X) f =
      G.model.atVector r.X (G.adjoint.act (F.T.τ t * u)⁻¹ f) := by
    rw [atVector_adjoint_act, inv_inv]
  change G.model.atVector (localAd (F.T.τ t * u) r.X) f = 0
  rw [hev, hact_b, map_smul, h0, smul_zero]

/-- Every weight occurring in `QBU F` is dominant (`d.Dominant χ`). -/
theorem qbu_weight_dominant {χ : F.P} {f : G.Q} (hf : f ∈ QBUWeight F d χ) (hne : f ≠ 0) :
    d.Dominant χ := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hreg : Flag.RegularCoefficients G.adjoint.rep.onPoints := by
    intro φ x
    exact ⟨Representation.coeff G.adjoint.rep φ x, fun g =>
      G.adjoint.rep.coeff_eval φ (G.pointDual g) x⟩
  have hhigh : d.weights.Highest G.adjoint.rep.onPoints χ f := by
    refine ⟨hf.2, fun u hu => ?_⟩
    rw [G.adjoint.act_rep]
    exact hf.1.2 u hu
  exact p.dominant hreg hhigh hne

/-- The torus action on the coordinate variables `X i` of `MvPolynomial d.roots K ≃ₐ[K] Q_B F`:
each coordinate `X i` has `F.T`-weight `+i.val`. -/
theorem Q_B_equiv_torus_X {p : d.RootGroups} (hs : p.RootSpaces) (i : d.roots)
    (t : TorusPoints K F.rank) :
    G.adjoint.act (F.T.τ t) (Q_B_equiv red F d hs (X i)).val =
      (character i.val t : K) • (Q_B_equiv red F d hs (X i)).val := by
  apply sub_eq_zero.mp
  apply (atVector_eq_zero_iff (G := G) _).mp
  intro v
  rw [map_sub, map_smul, smul_eq_mul, atVector_adjoint_act, Q_B_equiv_eval, Q_B_equiv_eval,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  let c := (VminusEquiv red F d hs).symm (mkVminus F v)
  let u : G.lie := ∑ j : d.roots, c j • (p.root j.val j.property).minus.vector
  have hmk_u : mkVminus F u = mkVminus F v := by
    change VminusEquiv red F d hs c = mkVminus F v
    exact LinearEquiv.apply_symm_apply _ _
  have hdiff : v - u ∈ borelLie F := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change mkVminus F (v - u) = 0
    rw [map_sub, hmk_u, sub_self]
  have hmk_ad : mkVminus F (localAd (F.T.τ t)⁻¹ v) =
      VminusEquiv red F d hs (fun j => (character j.val t : K) * c j) := by
    have hv_eq : v = u + (v - u) := by abel
    rw [hv_eq, map_add, map_add]
    have hb0 : mkVminus F (localAd (F.T.τ t)⁻¹ (v - u)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (borelLie_localAd_mem F (F.plus.inv_mem (torus_le_plus F ⟨t, rfl⟩)) hdiff)
    rw [hb0, add_zero]
    have hu_ad : localAd (F.T.τ t)⁻¹ u =
        ∑ j : d.roots, ((character j.val t : K) * c j) • (p.root j.val j.property).minus.vector := by
      simp only [u, map_sum, map_smul, ← map_inv, (p.root _ _).minus.vector_weight t⁻¹,
        character_neg, character_inv, inv_inv, smul_smul, mul_comm]
    rw [hu_ad]
    rfl
  rw [hmk_ad, LinearEquiv.symm_apply_apply, sub_self]

/-- Torus action on `Q_B_equiv red F d hs g` scales each monomial `m` by its weight
`∑ i ∈ m.support, (m i : ℤ) • i.val`. -/
theorem Q_B_equiv_torus_coeff {p : d.RootGroups} (hs : p.RootSpaces)
    (g : MvPolynomial d.roots K) (t : TorusPoints K F.rank) (m : d.roots →₀ ℕ) :
    ((Q_B_equiv red F d hs).symm ⟨G.adjoint.act (F.T.τ t) (Q_B_equiv red F d hs g).val,
      Q_B_adjoint_mem F (torus_le_plus F ⟨t, rfl⟩) (Q_B_equiv red F d hs g).property⟩).coeff m =
      (character (m.sum fun i k => (k : ℤ) • i.val) t : K) * g.coeff m := by
  let φ : MvPolynomial d.roots K →ₐ[K] MvPolynomial d.roots K :=
    MvPolynomial.aeval fun i : d.roots => MvPolynomial.C (character i.val t : K) * X i
  have hact_eq : (Q_B_equiv red F d hs).symm ⟨G.adjoint.act (F.T.τ t) (Q_B_equiv red F d hs g).val,
      Q_B_adjoint_mem F (torus_le_plus F ⟨t, rfl⟩) (Q_B_equiv red F d hs g).property⟩ = φ g := by
    apply (Q_B_equiv red F d hs).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    have hcomp : ((G.adjoint.act (F.T.τ t)).comp (Q_B F).val).comp (Q_B_equiv red F d hs).toAlgHom =
        ((Q_B F).val.comp (Q_B_equiv red F d hs).toAlgHom).comp φ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.val_apply, φ,
        MvPolynomial.aeval_X, MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul]
      exact Q_B_equiv_torus_X red F d hs i t
    exact AlgHom.congr_fun hcomp g
  rw [hact_eq]
  have hφ_mon (e : d.roots →₀ ℕ) (c : K) :
      φ (monomial e c) = monomial e ((character (e.sum fun i k => (k : ℤ) • i.val) t : K) * c) := by
    rw [monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Finsupp.prod, map_prod]
    simp only [φ, map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib]
    have hprod_C : (∏ i ∈ e.support, (MvPolynomial.C (σ := d.roots) (character i.val t : K)) ^ e i) =
        MvPolynomial.C (σ := d.roots) (character (e.sum fun i k => (k : ℤ) • i.val) t : K) := by
      rw [Finsupp.sum]
      induction e.support using Finset.induction_on with
      | empty => simp [character_zero]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← map_pow, ← map_mul, character_add,
          character_smul, show (e a : ℤ) = ((e a : ℕ) : ℤ) from rfl, zpow_natCast,
          Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hprod_C, monomial_eq, Finsupp.prod, ← mul_assoc, ← Algebra.algebraMap_eq_smul_one,
      ← MvPolynomial.C_eq_algebraMap, mul_comm (MvPolynomial.C c), ← map_mul]
  conv_lhs => rw [g.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  simp_rw [hφ_mon, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ g.support
  · rw [Finset.sum_eq_single_of_mem m hm, ite_eq_left rfl]
    intro e _ hem; exact ite_eq_right hem
  · rw [Finset.sum_eq_zero (fun e he => ite_eq_right (fun (h : e = m) => hm (h ▸ he))),
      MvPolynomial.notMem_support_iff.mp hm, mul_zero]

/-- If `g` corresponds to a weight-`χ` element of `Q_B F`, every monomial in `g.support` has
weight `χ`. -/
theorem Q_B_equiv_support_weight {p : d.RootGroups} (hs : p.RootSpaces)
    {χ : F.P} {g : MvPolynomial d.roots K}
    (hT : ∀ t : TorusPoints K F.rank,
      G.adjoint.act (F.T.τ t) (Q_B_equiv red F d hs g).val =
        (character χ t : K) • (Q_B_equiv red F d hs g).val)
    {m : d.roots →₀ ℕ} (hm : m ∈ g.support) :
    (m.sum fun i k => (k : ℤ) • i.val) = χ := by
  by_contra hne
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr hne)
  have h1 := Q_B_equiv_torus_coeff red F d hs g t m
  have h2 : (Q_B_equiv red F d hs).symm ⟨G.adjoint.act (F.T.τ t) (Q_B_equiv red F d hs g).val,
      Q_B_adjoint_mem F (torus_le_plus F ⟨t, rfl⟩) (Q_B_equiv red F d hs g).property⟩ =
      (character χ t : K) • g := by
    apply (Q_B_equiv red F d hs).injective
    rw [AlgEquiv.apply_symm_apply, map_smul]
    exact Subtype.ext (hT t)
  rw [h2, coeff_smul, smul_eq_mul] at h1
  have hce : g.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have heq : character (m.sum fun i k => (k : ℤ) • i.val) t = character χ t :=
    Units.ext (mul_right_cancel₀ hce h1.symm)
  apply ht
  rw [sub_eq_add_neg, character_add, character_neg, heq, mul_inv_cancel, character_zero]

theorem restrictLK_eval {p : d.RootGroups} (hs : p.RootSpaces) (g : MvPolynomial d.roots K)
    (y : d.cascade → K) :
    MvPolynomial.aeval y (restrictLK d g) =
      G.model.atVector (∑ i : d.cascade, y i • (p.member i).minus.vector)
        (Q_B_equiv red F d hs g).val := by
  classical
  rw [Q_B_equiv_eval]
  have hcoord : (VminusEquiv red F d hs).symm
      (mkVminus F (∑ i : d.cascade, y i • (p.member i).minus.vector)) =
      fun j : d.roots => if h : j.val ∈ d.cascade then y ⟨j.val, h⟩ else 0 := by
    apply (VminusEquiv red F d hs).injective
    rw [LinearEquiv.apply_symm_apply]
    change mkVminus F (∑ i : d.cascade, y i • (p.member i).minus.vector) =
      mkVminus F (∑ j : d.roots,
        (if h : j.val ∈ d.cascade then y ⟨j.val, h⟩ else 0) • (p.root j.val j.property).minus.vector)
    congr 1
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, by
      by_contra hnot
      simp [hnot] at *⟩) ?_ ?_ ?_ ?_
    · intro j _ _; exact Finset.mem_univ _
    · intro j₁ _ _ j₂ _ _ h; exact Subtype.ext (congrArg (Subtype.val : d.cascade → F.P) h)
    · intro i _ hi
      refine ⟨⟨i.val, d.recursion.subset i.property⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
      simpa [i.property] using hi
    · intro j _ hj
      have hjc : j.val ∈ d.cascade := by
        by_contra hnot; simp [hnot] at hj
      simp only [hjc, ↓reduceDIte]
  rw [hcoord]
  have hcomp : (MvPolynomial.aeval y).comp (restrictLK d) =
      MvPolynomial.aeval (fun j : d.roots => if h : j.val ∈ d.cascade then y ⟨j.val, h⟩ else 0) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, restrictLK, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with h
    · rw [MvPolynomial.aeval_X]
    · rw [map_zero]
  exact AlgHom.congr_fun hcomp g

/-- If `f ∈ QBUWeight F d χ` is nonzero, then `χ ∈ Λ_K d`, `Even (d.degree χ)`,
`f` is homogeneous of degree `(d.degree χ / 2).toNat`, and its restriction to `L_K` is the pure
monomial `(atVector r.X f) * ∏ i : d.cascade, X i ^ (pair χ (coroot i) / 2).toNat`. -/
theorem qbu_weight_structure (r : d.CascadeParameters) {p : d.RootGroups} (hs : p.RootSpaces)
    (he : ∀ i : d.cascade, p.member i = r.root i) {χ : F.P} {f : G.Q}
    (hf : f ∈ QBUWeight F d χ) (hne : f ≠ 0) :
    χ ∈ Λ_K d ∧ Even (d.degree χ) ∧
      f.IsHomogeneous (d.degree χ / 2).toNat ∧
      (∀ i : d.cascade, Even (Lattice.pair χ (d.coroot i.val))) ∧
      restrictLK d ((Q_B_equiv red F d hs).symm ⟨f, hf.1.1⟩) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : d.cascade =>
            (Lattice.pair χ (d.coroot i.val) / 2).toNat)
          (G.model.atVector r.X f) := by
  classical
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  have hexp : d.Expansion := hs.lattice rank.central
  have hw0 : d.InvolutiveLongest := w0_involutive red F d
  have hdom : d.Dominant χ := qbu_weight_dominant red F d hf hne
  obtain ⟨hfB, hfU, hfT⟩ := (mem_QBUWeight F d χ f).mp hf
  let g : MvPolynomial d.roots K := (Q_B_equiv red F d hs).symm ⟨f, hfB⟩
  have hg_eq : (Q_B_equiv red F d hs g).val = f :=
    congrArg Subtype.val ((Q_B_equiv red F d hs).apply_symm_apply ⟨f, hfB⟩)
  have hatX_ne : G.model.atVector r.X f ≠ 0 :=
    fun h0 => hne (qbu_unique_of_at_X red F d r hf h0)
  have hrX_eq : r.X = ∑ i : d.cascade, (1 : K) • (p.member i).minus.vector := by
    simp only [one_smul, CascadeParameters.X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i]; rfl
  have hres_at1 : MvPolynomial.aeval (fun _ : d.cascade => (1 : K)) (restrictLK d g) =
      G.model.atVector r.X f := by
    rw [restrictLK_eval red F d hs g (fun _ => 1), ← hrX_eq, hg_eq]
  have hres_ne : restrictLK d g ≠ 0 := fun h0 =>
    hatX_ne (by rw [← hres_at1, h0, map_zero])
  have hres_mon (m : d.roots →₀ ℕ) (c : K) :
      restrictLK d (monomial m c) =
        if ∀ j ∈ m.support, j.val ∈ d.cascade then
          monomial (Finsupp.equivFunOnFinite.symm fun i : d.cascade =>
            m ⟨i.val, d.recursion.subset i.property⟩) c
        else 0 := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [restrictLK, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    by_cases hall : ∀ j ∈ m.support, j.val ∈ d.cascade
    · rw [ite_eq_left hall]
      have hprod : (∏ j ∈ m.support, (if h : j.val ∈ d.cascade then
            (X ⟨j.val, h⟩ : MvPolynomial d.cascade K) else 0) ^ m j) =
          ∏ i : d.cascade, X i ^ m ⟨i.val, d.recursion.subset i.property⟩ := by
        symm
        refine Finset.prod_bij_ne_one (fun i _ _ => ⟨i.val, d.recursion.subset i.property⟩)
          ?_ ?_ ?_ ?_
        · intro i _ hne1
          rw [Finsupp.mem_support_iff]
          intro h0; exact hne1 (by rw [h0, pow_zero])
        · intro i₁ _ _ i₂ _ _ h; exact Subtype.ext (congrArg (Subtype.val : d.roots → F.P) h)
        · intro j hj hj1
          exact ⟨⟨j.val, hall j hj⟩, Finset.mem_univ _, by simpa [hall j hj] using hj1, Subtype.ext rfl⟩
        · intro i _ _; simp only [i.property, ↓reduceDIte]
      rw [hprod, monomial_eq, Finsupp.prod, ← MvPolynomial.C_eq_algebraMap]
      congr 1
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff] at hi
      rw [hi, pow_zero]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j, hj, hjnot⟩ := hall
      have hmj : m j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have h0 : (if h : j.val ∈ d.cascade then (X ⟨j.val, h⟩ : MvPolynomial d.cascade K) else 0) ^ m j = 0 := by
        simp only [hjnot, ↓reduceDIte, zero_pow hmj]
      rw [Finset.prod_eq_zero hj h0, mul_zero]
  have he_wt : ∀ e ∈ (restrictLK d g).support, ∑ i : d.cascade, (e i : ℤ) • i.val = χ := by
    intro e he
    have hcoeff_ne : (restrictLK d g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [g.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff_ne
    obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    rw [hres_mon] at hm_ne
    split_ifs at hm_ne with hall
    · rw [MvPolynomial.coeff_monomial] at hm_ne
      split_ifs at hm_ne with hme
      · subst hme
        have hwt := Q_B_equiv_support_weight red F d hs (hg_eq.symm ▸ hfT) hm
        rw [← hwt, Finsupp.sum]
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, by
          by_contra hnot; exact absurd (hall j (by assumption)) hnot⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro j₁ _ _ j₂ _ _ h; exact Subtype.ext (congrArg (Subtype.val : d.cascade → F.P) h)
        · intro i _ hi
          have hmi : m ⟨i.val, d.recursion.subset i.property⟩ ≠ 0 := by
            intro h0; exact hi (by simp [h0])
          exact ⟨⟨i.val, d.recursion.subset i.property⟩, Finsupp.mem_support_iff.mpr hmi,
            by simpa using hi, Subtype.ext rfl⟩
        · intro j hj _
          change ((m j : ℤ) • j.val) = (m ⟨j.val, d.recursion.subset (hall j hj)⟩ : ℤ) • j.val
          rfl
      · exact (hm_ne rfl).elim
    · simp at hm_ne
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hres_ne
  have hχ_eq : ∑ i : d.cascade, (e₀ i : ℤ) • i.val = χ := he_wt e₀ he₀
  have hχ_span : χ ∈ Submodule.span ℤ (d.cascade : Set F.P) := by
    rw [← hχ_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span i.property)
  have hχ_pair (e : d.cascade →₀ ℕ) (he : ∑ i : d.cascade, (e i : ℤ) • i.val = χ) (j : d.cascade) :
      Lattice.pair χ (d.coroot j.val) = 2 * (e j : ℤ) := by
    have hcs := hexp.pairing_sum hw0 (fun i : d.cascade => (e i : ℤ)) j
    change Lattice.pair (∑ i : d.cascade, (e i : ℤ) • i.val) (d.coroot j.val) = (e j : ℤ) * 2 at hcs
    rw [he] at hcs
    omega
  have hpair_even (j : d.cascade) : Even (Lattice.pair χ (d.coroot j.val)) := by
    rw [hχ_pair e₀ hχ_eq j]
    exact ⟨(e₀ j : ℤ), by omega⟩
  have he_unique (e : d.cascade →₀ ℕ) (he : e ∈ (restrictLK d g).support) :
      e = Finsupp.equivFunOnFinite.symm fun j : d.cascade =>
        (Lattice.pair χ (d.coroot j.val) / 2).toNat := by
    ext j
    have hp := hχ_pair e (he_wt e he) j
    change e j = (Lattice.pair χ (d.coroot j.val) / 2).toNat
    omega
  let e_target : d.cascade →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j : d.cascade =>
      (Lattice.pair χ (d.coroot j.val) / 2).toNat
  have hres_single : restrictLK d g = MvPolynomial.monomial e_target (G.model.atVector r.X f) := by
    have hsup : (restrictLK d g).support = {e_target} := by
      ext e
      rw [Finset.mem_singleton]
      refine ⟨he_unique e, fun h => ?_⟩
      subst h
      change Finsupp.equivFunOnFinite.symm _ ∈ _
      rwa [← he_unique e₀ he₀]
    have hmono : restrictLK d g = MvPolynomial.monomial e_target ((restrictLK d g).coeff e_target) := by
      conv_lhs => rw [(restrictLK d g).as_sum, hsup, Finset.sum_singleton]
    have hcoeff : (restrictLK d g).coeff e_target = G.model.atVector r.X f := by
      have h1 := congrArg (MvPolynomial.aeval (fun _ : d.cascade => (1 : K))) hmono
      rw [hres_at1, aeval_monomial, Algebra.algebraMap_self_apply] at h1
      have hp1 : (e_target.prod fun _ k => (1 : K) ^ k) = 1 :=
        Finset.prod_eq_one fun _ _ => one_pow _
      rw [hp1, mul_one] at h1
      exact h1.symm
    rwa [hcoeff] at hmono
  have hdeg_eq : d.degree χ = 2 * ((Finsupp.degree e_target : ℕ) : ℤ) := by
    rw [d.degree_sum, ← Finset.sum_attach d.cascade (fun b => Lattice.pair χ (d.coroot b))]
    have he0_eq : e₀ = e_target := he_unique e₀ he₀
    calc
      ∑ j : d.cascade, Lattice.pair χ (d.coroot j.val) = ∑ j : d.cascade, 2 * (e_target j : ℤ) :=
        Finset.sum_congr rfl fun j _ => by rw [hχ_pair e₀ hχ_eq j, he0_eq]
      _ = 2 * ∑ j : d.cascade, (e_target j : ℤ) := (Finset.mul_sum _ _ _).symm
      _ = 2 * ((Finsupp.degree e_target : ℕ) : ℤ) := by
        congr 1
        rw [Finsupp.degree, ← Nat.cast_sum]
        congr 1
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
          Finsupp.notMem_support_iff.mp hj
  have hdeg_even : Even (d.degree χ) := ⟨((Finsupp.degree e_target : ℕ) : ℤ), by omega⟩
  have hdeg_nat : (d.degree χ / 2).toNat = Finsupp.degree e_target := by omega
  have hhom : f.IsHomogeneous (d.degree χ / 2).toNat := by
    have hcomp_zero (m : ℕ) (hm : m ≠ (d.degree χ / 2).toNat) :
        MvPolynomial.homogeneousComponent m f = 0 := by
      have hmem : MvPolynomial.homogeneousComponent m f ∈ QBUWeight F d χ := by
        refine ⟨QBU_homogeneousComponent_mem red F m hf.1, ?_⟩
        change MvPolynomial.homogeneousComponent m f ∈ d.weights.eig G.adjoint.rep.onPoints χ
        rw [d.eig_iff G.adjoint.rep]
        intro t
        rw [G.adjoint.act_rep]
        have hhom_act (n : ℕ) :
            G.adjoint.act (F.T.τ t) (MvPolynomial.homogeneousComponent n f) ∈
              MvPolynomial.homogeneousSubmodule G.Index K n := by
          rw [G.adjoint.act_apply]
          exact G.adjoint_graded red.smooth (MvPolynomial.homogeneousComponent_mem n f)
            (G.pointDual (F.T.τ t))
        have hsum : G.adjoint.act (F.T.τ t) f =
            ∑ n ∈ Finset.range (f.totalDegree + 1),
              G.adjoint.act (F.T.τ t) (MvPolynomial.homogeneousComponent n f) := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
          rw [map_sum]
        have h1 := congrArg (MvPolynomial.homogeneousComponent m) (hsum.symm.trans (hfT t))
        rw [map_smul, map_sum] at h1
        by_cases hmr : m ∈ Finset.range (f.totalDegree + 1)
        · rw [Finset.sum_eq_single_of_mem m hmr] at h1
          · rw [MvPolynomial.homogeneousComponent_of_mem (hhom_act m), ite_eq_left rfl] at h1
            exact h1
          · intro n _ hnm
            rw [MvPolynomial.homogeneousComponent_of_mem (hhom_act n), ite_eq_right (Ne.symm hnm)]
        · have hm_gt : f.totalDegree < m := by rw [Finset.mem_range] at hmr; omega
          rw [MvPolynomial.homogeneousComponent_eq_zero m f hm_gt, map_zero, smul_zero]
      apply qbu_unique_of_at_X red F d r hmem
      have hg_hom : (Q_B_equiv red F d hs (MvPolynomial.homogeneousComponent m g)).val =
          MvPolynomial.homogeneousComponent m f := by
        have hdecomp : g = ∑ n ∈ Finset.range (g.totalDegree + 1),
            MvPolynomial.homogeneousComponent n g := (MvPolynomial.sum_homogeneousComponent g).symm
        have hf_eq : f = ∑ n ∈ Finset.range (g.totalDegree + 1),
            (Q_B_equiv red F d hs (MvPolynomial.homogeneousComponent n g)).val := by
          rw [← hg_eq]; conv_lhs => rw [hdecomp, map_sum]
          change (Q_B F).val _ = _; rw [map_sum]; rfl
        rw [hf_eq, map_sum]
        by_cases hmr : m ∈ Finset.range (g.totalDegree + 1)
        · rw [Finset.sum_eq_single_of_mem m hmr]
          · rw [MvPolynomial.homogeneousComponent_of_mem
              ((Q_B_equiv_homogeneous red F d hs m _).mpr
                (MvPolynomial.homogeneousComponent_isHomogeneous m g)), ite_eq_left rfl]
          · intro n _ hnm
            rw [MvPolynomial.homogeneousComponent_of_mem
              ((Q_B_equiv_homogeneous red F d hs n _).mpr
                (MvPolynomial.homogeneousComponent_isHomogeneous n g)), ite_eq_right (Ne.symm hnm)]
        · have hm_gt : g.totalDegree < m := by rw [Finset.mem_range] at hmr; omega
          rw [MvPolynomial.homogeneousComponent_eq_zero m g hm_gt, map_zero, ZeroMemClass.coe_zero]
          symm
          refine Finset.sum_eq_zero fun n hn => ?_
          have hnm : n ≠ m := by rw [Finset.mem_range] at hn; omega
          rw [MvPolynomial.homogeneousComponent_of_mem
            ((Q_B_equiv_homogeneous red F d hs n _).mpr
              (MvPolynomial.homogeneousComponent_isHomogeneous n g)), ite_eq_right (Ne.symm hnm)]
      rw [← hg_hom, hrX_eq, ← restrictLK_eval red F d hs]
      have hres_hom : restrictLK d (MvPolynomial.homogeneousComponent m g) =
          MvPolynomial.homogeneousComponent m (restrictLK d g) := by
        have hmap_hom (n : ℕ) (q : MvPolynomial d.roots K) (hq : q.IsHomogeneous n) :
            (restrictLK d q).IsHomogeneous n := by
          rw [q.as_sum, map_sum]
          refine IsHomogeneous.sum _ _ _ fun e he => ?_
          rw [hres_mon]
          split_ifs with hall
          · refine isHomogeneous_monomial _ ?_
            have hdeg_e : Finsupp.degree e = n := by
              rw [Finsupp.degree_eq_weight_one]
              exact hq (MvPolynomial.mem_support_iff.mp he)
            rw [← hdeg_e, Finsupp.degree, Finsupp.degree]
            refine Finset.sum_bij (fun i _ => ⟨i.val, d.recursion.subset i.property⟩)
              ?_ ?_ ?_ ?_
            · intro i hi
              rw [Finsupp.mem_support_iff] at hi ⊢
              exact hi
            · intro i₁ _ i₂ _ h; exact Subtype.ext (congrArg (Subtype.val : d.roots → F.P) h)
            · intro j hj
              refine ⟨⟨j.val, hall j hj⟩, ?_, Subtype.ext rfl⟩
              rw [Finsupp.mem_support_iff] at hj ⊢
              exact hj
            · intro _ _; rfl
          · exact isHomogeneous_zero _ _ _
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent g, map_sum, map_sum]
        by_cases hmr : m ∈ Finset.range (g.totalDegree + 1)
        · rw [Finset.sum_eq_single_of_mem m hmr]
          · rw [MvPolynomial.homogeneousComponent_of_mem
              (hmap_hom m _ (MvPolynomial.homogeneousComponent_isHomogeneous m g)), ite_eq_left rfl]
          · intro n _ hnm
            rw [MvPolynomial.homogeneousComponent_of_mem
              (hmap_hom n _ (MvPolynomial.homogeneousComponent_isHomogeneous n g)),
              ite_eq_right (Ne.symm hnm)]
        · have hm_gt : g.totalDegree < m := by rw [Finset.mem_range] at hmr; omega
          rw [MvPolynomial.homogeneousComponent_eq_zero m g hm_gt, map_zero]
          symm
          refine Finset.sum_eq_zero fun n hn => ?_
          have hnm : n ≠ m := by rw [Finset.mem_range] at hn; omega
          rw [MvPolynomial.homogeneousComponent_of_mem
            (hmap_hom n _ (MvPolynomial.homogeneousComponent_isHomogeneous n g)),
            ite_eq_right (Ne.symm hnm)]
      rw [hres_hom, hres_single, MvPolynomial.homogeneousComponent_of_mem
        (isHomogeneous_monomial _ rfl),
        ite_eq_right (by omega), map_zero]
    have hsum : f = MvPolynomial.homogeneousComponent (d.degree χ / 2).toNat f := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
      by_cases hmr : (d.degree χ / 2).toNat ∈ Finset.range (f.totalDegree + 1)
      · rw [Finset.sum_eq_single_of_mem _ hmr]
        intro m _ hm; exact hcomp_zero m hm
      · rw [Finset.sum_eq_zero (fun m hm => hcomp_zero m (fun h => hmr (h ▸ hm))),
          MvPolynomial.homogeneousComponent_eq_zero _ f (by rw [Finset.mem_range] at hmr; omega)]
    rw [hsum]
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ f
  exact ⟨⟨hdom, hχ_span⟩, hdeg_even, hhom, hpair_even, hres_single⟩

/-! ### 3. Square-root existence for every `χ ∈ Λ_K d` (`degrees.tex` L348–359) -/

/-- Helper 1a: for any `U`-fixed `pχ ∈ Q_B F` with `atVector r.X pχ = 1` and any positive root `α`,
the directional derivative of `P = Q_B_equiv⁻¹ pχ` at `X̄` along `[e_α, X̄]` vanishes. -/
private theorem qbu_pderiv_zero_ad_gen (r : d.CascadeParameters) {p : d.RootGroups}
    (hs : p.RootSpaces) {pχ : G.Q} (hpχ_QB : pχ ∈ Q_B F)
    (hpχ_U : pχ ∈ G.adjoint.upperFixed F) (hpχ_X : G.model.atVector r.X pχ = 1)
    (α : d.roots) :
    let P := (Q_B_equiv red F d hs).symm ⟨pχ, hpχ_QB⟩
    let x₀ := (VminusEquiv red F d hs).symm (mkVminus F r.X)
    ∑ i : d.roots, ((VminusEquiv red F d hs).symm
        (mkVminus F (G.model.ad (p.root α.val α.property).plus.vector r.X)) i) *
      MvPolynomial.aeval x₀ (MvPolynomial.pderiv i P) = 0 := by
  classical
  let P : MvPolynomial d.roots K := (Q_B_equiv red F d hs).symm ⟨pχ, hpχ_QB⟩
  have hP_eq : (Q_B_equiv red F d hs P).val = pχ :=
    congrArg Subtype.val ((Q_B_equiv red F d hs).apply_symm_apply ⟨pχ, hpχ_QB⟩)
  let x₀ : d.roots → K := (VminusEquiv red F d hs).symm (mkVminus F r.X)
  let par := (p.root α.val α.property).plus
  obtain ⟨N, hN2, hNexp⟩ := par.expansion r.X
  let coord : ℕ → d.roots → K := fun n =>
    (VminusEquiv red F d hs).symm (mkVminus F (par.term r.X n))
  let q : d.roots → Polynomial K := fun i =>
    ∑ n ∈ Finset.range N, Polynomial.C (coord n i) * Polynomial.X ^ n
  have hq_eval (t : K) (i : d.roots) :
      (q i).eval t = (VminusEquiv red F d hs).symm (mkVminus F (localAd (par.u t) r.X)) i := by
    rw [hNexp t, map_sum, map_sum]
    change (Polynomial.evalRingHom t) (∑ n ∈ Finset.range N,
        Polynomial.C (coord n i) * Polynomial.X ^ n) =
      (∑ n ∈ Finset.range N, ((VminusEquiv red F d hs).symm (mkVminus F (t ^ n • par.term r.X n)))) i
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    change Polynomial.eval t (Polynomial.C (coord n i) * Polynomial.X ^ n) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hq0 (i : d.roots) : (q i).coeff 0 = x₀ i := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq_eval 0 i, par.zero, localAd_one]
  have hq1 (i : d.roots) :
      (q i).coeff 1 = (VminusEquiv red F d hs).symm (mkVminus F (G.model.ad par.vector r.X)) i := by
    change (Polynomial.lcoeff K 1) (q i) = _
    rw [show q i = ∑ n ∈ Finset.range N, Polynomial.C (coord n i) * Polynomial.X ^ n from rfl,
      map_sum, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · change (Polynomial.C (coord 1 i) * Polynomial.X ^ 1).coeff 1 = _
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      dsimp only [coord]
      rw [par.term_one, G.model.ad_symm]
    · intro n _ hn
      change (Polynomial.C (coord n i) * Polynomial.X ^ n).coeff 1 = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hn)]
  have hconst : MvPolynomial.aeval (R := K) q P = 1 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_one]
    have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (R := K) q).toRingHom =
        (MvPolynomial.aeval (R := K) (fun i => (q i).eval t)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have hev := RingHom.congr_fun hcomp P
    change (MvPolynomial.aeval (R := K) q P).eval t = MvPolynomial.aeval (fun i => (q i).eval t) P at hev
    rw [hev]
    have hfun : (fun i => (q i).eval t) =
        (VminusEquiv red F d hs).symm (mkVminus F (localAd (par.u t) r.X)) :=
      funext (hq_eval t)
    rw [hfun, ← Q_B_equiv_eval, hP_eq]
    have huU : (par.u t)⁻¹ ∈ F.U := unipotents_inv ((p.root α.val α.property).positive t)
    rw [← inv_inv (par.u t), ← atVector_adjoint_act, hpχ_U _ huU, hpχ_X]
  have hline := aeval_poly_coeff_one q P
  simp_rw [hq0, hq1] at hline
  rw [hconst, show (1 : Polynomial K).coeff 1 = 0 from by
    rw [← Polynomial.C_1]; exact Polynomial.coeff_C_succ] at hline
  exact hline.symm

/-- Helper 1 for `qbu_exists_generator`: for `χ ∈ Λ_K d`, the differential of `p_χ` at `X̄`
vanishes on all of `V_- = (Lie U) · X̄ ⊕ L_K` (`eq:transverse`). -/
private theorem qbu_pderiv_zero_at_X (r : d.CascadeParameters) {p : d.RootGroups}
    (hs : p.RootSpaces) (he : ∀ i : d.cascade, p.member i = r.root i) (χ : Λ_K d) :
    let P := (Q_B_equiv red F d hs).symm
      ⟨initialForm red F d r χ.property.1, initialForm_mem_Q_B red F d r χ.property.1⟩
    let x₀ := (VminusEquiv red F d hs).symm (mkVminus F r.X)
    ∀ v : Vminus F,
      ∑ i : d.roots, ((VminusEquiv red F d hs).symm v i) *
        MvPolynomial.aeval x₀ (MvPolynomial.pderiv i P) = 0 := by
  classical
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  have hexp : d.Expansion := hs.lattice rank.central
  have hw0 : d.InvolutiveLongest := w0_involutive red F d
  have hχΓ : χ.val ∈ d.Γ :=
    (Submodule.span_le.mpr fun b hb => hexp.root_gamma hw0 b hb) χ.property.2
  have hχ_star : -d.w₀ χ.val = χ.val := ((d.mem_Γ χ.val).mp hχΓ).symm
  have hχ_even_pair (j : d.cascade) : Even (Lattice.pair χ.val (d.coroot j.val)) := by
    have hall : ∀ x ∈ Submodule.span ℤ (d.cascade : Set F.P),
        Even (Lattice.pair x (d.coroot j.val)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem b hb =>
        by_cases hbj : b = j.val
        · subst hbj; rw [(d.reflection _ (d.recursion.subset j.property)).1]; exact ⟨1, rfl⟩
        · rw [hexp.orthogonal hw0 hb j.property hbj]; exact ⟨0, rfl⟩
      | zero => rw [zero_pair]; exact ⟨0, rfl⟩
      | add x y _ _ hx hy => rw [add_pair]; exact hx.add hy
      | smul c x _ hx => rw [smul_pair]; exact hx.mul_left c
    exact hall χ.val χ.property.2
  let pχ : G.Q := initialForm red F d r χ.property.1
  have hpχ_QB : pχ ∈ Q_B F := initialForm_mem_Q_B red F d r χ.property.1
  have hpχ_U : pχ ∈ G.adjoint.upperFixed F := initialForm_upperFixed red F d r χ.property.1
  have hpχ_T (t : TorusPoints K F.rank) :
      G.adjoint.act (F.T.τ t) pχ = (character (χ.val + χ.val) t : K) • pχ := by
    have h := initialForm_torus_weight red F d r χ.property.1 t
    rwa [hχ_star] at h
  have hpχ_wt : pχ ∈ QBUWeight F d (χ.val + χ.val) :=
    (mem_QBUWeight F d (χ.val + χ.val) pχ).mpr ⟨hpχ_QB, hpχ_U, hpχ_T⟩
  have hpχ_X : G.model.atVector r.X pχ = 1 := initialForm_at_X red F d r χ.property.1
  have hpχ_ne : pχ ≠ 0 := fun h0 => one_ne_zero (by rw [← hpχ_X, h0, map_zero])
  let P : MvPolynomial d.roots K := (Q_B_equiv red F d hs).symm ⟨pχ, hpχ_QB⟩
  have hP_eq : (Q_B_equiv red F d hs P).val = pχ :=
    congrArg Subtype.val ((Q_B_equiv red F d hs).apply_symm_apply ⟨pχ, hpχ_QB⟩)
  let x₀ : d.roots → K := (VminusEquiv red F d hs).symm (mkVminus F r.X)
  let D : Vminus F →ₗ[K] K :=
    { toFun := fun v => ∑ i : d.roots, ((VminusEquiv red F d hs).symm v i) *
          MvPolynomial.aeval x₀ (MvPolynomial.pderiv i P)
      map_add' := fun v w => by
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
          RingHom.id_apply] }
  change ∀ v : Vminus F, D v = 0
  have hD_LK_gen (j₀ : d.cascade) : D (mkVminus F (r.E j₀)) = 0 := by
    have hstruct := qbu_weight_structure red F d r hs he hpχ_wt hpχ_ne
    have hresP : restrictLK d P = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i : d.cascade =>
          (Lattice.pair (χ.val + χ.val) (d.coroot i.val) / 2).toNat) 1 := by
      rw [← hpχ_X]; exact hstruct.2.2.2.2
    let q : d.roots → Polynomial K := fun i =>
      Polynomial.C (x₀ i) +
      Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F (r.E j₀)) i) * Polynomial.X
    have hq0 (i : d.roots) : (q i).coeff 0 = x₀ i := by
      simp [q, Polynomial.coeff_C_zero]
    have hq1 (i : d.roots) : (q i).coeff 1 = (VminusEquiv red F d hs).symm (mkVminus F (r.E j₀)) i := by
      simp [q, Polynomial.coeff_C_succ]
    have hline := aeval_poly_coeff_one q P
    simp_rw [hq0, hq1] at hline
    let q_cas : d.cascade → Polynomial K := fun i =>
      1 + (if i = j₀ then Polynomial.X else 0)
    have hpoly_eq : MvPolynomial.aeval (R := K) q P =
        MvPolynomial.aeval (R := K) q_cas (restrictLK d P) := by
      apply Polynomial.funext
      intro t
      have h1 : (MvPolynomial.aeval (R := K) q P).eval t =
          G.model.atVector (r.X + t • r.E j₀) pχ := by
        rw [← hP_eq, Q_B_equiv_eval, map_add, map_smul, map_add, map_smul]
        have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (R := K) q).toRingHom =
            (MvPolynomial.aeval (R := K) (fun i => (q i).eval t)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        have hev := RingHom.congr_fun hcomp P
        change (MvPolynomial.aeval (R := K) q P).eval t = MvPolynomial.aeval (fun i => (q i).eval t) P at hev
        rw [hev]
        have hfun : (fun i => (q i).eval t) =
            (VminusEquiv red F d hs).symm (mkVminus F r.X) +
              t • (VminusEquiv red F d hs).symm (mkVminus F (r.E j₀)) := by
          funext i
          simp only [q, x₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t]
        rw [hfun]
      have h2 : (MvPolynomial.aeval (R := K) q_cas (restrictLK d P)).eval t =
          G.model.atVector (r.X + t • r.E j₀) pχ := by
        have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (R := K) q_cas).toRingHom =
            (MvPolynomial.aeval (R := K) (fun i => (q_cas i).eval t)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        have hev := RingHom.congr_fun hcomp (restrictLK d P)
        change (MvPolynomial.aeval (R := K) q_cas (restrictLK d P)).eval t =
          MvPolynomial.aeval (fun i => (q_cas i).eval t) (restrictLK d P) at hev
        rw [hev, restrictLK_eval red F d hs P, hP_eq]
        congr 1
        have hsplit : ∀ i : d.cascade,
            (q_cas i).eval t • (p.member i).minus.vector =
              r.E i + (if i = j₀ then t • r.E j₀ else 0) := fun i => by
          rw [he i]
          change (1 + (if i = j₀ then Polynomial.X else (0 : Polynomial K))).eval t • r.E i = _
          rw [Polynomial.eval_add, Polynomial.eval_one]
          split_ifs with hij
          · subst hij; rw [Polynomial.eval_X, add_smul, one_smul]
          · rw [Polynomial.eval_zero, add_zero, one_smul, add_zero]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        have hsum2 : (∑ i : d.cascade, if i = j₀ then t • r.E j₀ else 0) = t • r.E j₀ := by
          rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _), ite_eq_left rfl]
          intro i _ hij; exact ite_eq_right hij
        rw [hsum2]
        rfl
      rw [h1, h2]
    have hsq : ∃ h : Polynomial K, MvPolynomial.aeval (R := K) q P = h ^ 2 := by
      rw [hpoly_eq, hresP, aeval_monomial, Algebra.algebraMap_eq_smul_one, one_smul, Finsupp.prod]
      let e_half : d.cascade → ℕ := fun i => (Lattice.pair χ.val (d.coroot i.val) / 2).toNat
      refine ⟨∏ i ∈ (Finsupp.equivFunOnFinite.symm fun i : d.cascade =>
          (Lattice.pair (χ.val + χ.val) (d.coroot i.val) / 2).toNat).support,
        q_cas i ^ e_half i, ?_⟩
      rw [one_mul, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul]
      congr 1
      change (Lattice.pair (χ.val + χ.val) (d.coroot i.val) / 2).toNat = e_half i * 2
      obtain ⟨k, hk⟩ := hχ_even_pair i
      have hnn : 0 ≤ Lattice.pair χ.val (d.coroot i.val) :=
        χ.property.1 i.val (d.recursion.subset i.property)
      rw [add_pair]
      dsimp only [e_half]
      omega
    obtain ⟨h, hh⟩ := hsq
    change ∑ i : d.roots, ((VminusEquiv red F d hs).symm (mkVminus F (r.E j₀)) i) *
      MvPolynomial.aeval x₀ (MvPolynomial.pderiv i P) = 0
    rw [← hline, hh, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, mul_comm (h.coeff 1)]
    exact CharTwo.add_self_eq_zero _
  have hD_LK : ∀ v ∈ L_K F r.E, D v = 0 := by
    intro v hv
    rw [L_K] at hv
    induction hv using Submodule.span_induction with
    | mem u hu => obtain ⟨j₀, rfl⟩ := hu; exact hD_LK_gen j₀
    | zero => exact map_zero D
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hD_ad : ∀ v ∈ adImage F d r.E, D v = 0 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [unipotentLie_eq_span red F d hs] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      change D (mkVminus F (G.model.ad r.X (p.root α.val α.property).plus.vector)) = 0
      rw [G.model.ad_symm]
      exact qbu_pderiv_zero_ad_gen red F d r hs hpχ_QB hpχ_U hpχ_X α
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  intro v
  have htr := transverse red F d (r.formulas red).nonzero
  have hmem_top : v ∈ adImage F d r.E ⊔ L_K F r.E := by
    rw [htr.sup_eq_top]; trivial
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hmem_top
  rw [map_add, hD_ad v₁ hv₁, hD_LK v₂ hv₂, add_zero]

/-- For every `χ ∈ Λ_K d`, the initial form `p_χ` of weight `2χ` is a square `q_χ ^ 2` in `Q_B F`,
where `q_χ ∈ QBUWeight F d χ` and `G.model.atVector r.X q_χ = 1`. -/
theorem qbu_exists_generator (r : d.CascadeParameters) (χ : Λ_K d) :
    ∃ q : G.Q, q ∈ QBUWeight F d χ.val ∧
      q ^ 2 = initialForm red F d r χ.property.1 ∧
      G.model.atVector r.X q = 1 := by
  classical
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  obtain ⟨p, hs, he⟩ := r.extend red
  have hexp : d.Expansion := hs.lattice rank.central
  have hw0 : d.InvolutiveLongest := w0_involutive red F d
  have hχΓ : χ.val ∈ d.Γ :=
    (Submodule.span_le.mpr fun b hb => hexp.root_gamma hw0 b hb) χ.property.2
  have hχ_star : -d.w₀ χ.val = χ.val := ((d.mem_Γ χ.val).mp hχΓ).symm
  let pχ : G.Q := initialForm red F d r χ.property.1
  have hpχ_QB : pχ ∈ Q_B F := initialForm_mem_Q_B red F d r χ.property.1
  have hpχ_U : pχ ∈ G.adjoint.upperFixed F := initialForm_upperFixed red F d r χ.property.1
  have hpχ_T (t : TorusPoints K F.rank) :
      G.adjoint.act (F.T.τ t) pχ = (character (χ.val + χ.val) t : K) • pχ := by
    have h := initialForm_torus_weight red F d r χ.property.1 t
    rwa [hχ_star] at h
  have hpχ_X : G.model.atVector r.X pχ = 1 := initialForm_at_X red F d r χ.property.1
  let P : MvPolynomial d.roots K := (Q_B_equiv red F d hs).symm ⟨pχ, hpχ_QB⟩
  have hP_eq : (Q_B_equiv red F d hs P).val = pχ :=
    congrArg Subtype.val ((Q_B_equiv red F d hs).apply_symm_apply ⟨pχ, hpχ_QB⟩)
  let x₀ : d.roots → K := (VminusEquiv red F d hs).symm (mkVminus F r.X)
  have hdP_at_X := qbu_pderiv_zero_at_X red F d r hs he χ
  -- Propagate vanishing of `pderiv i P` from `X̄` to all of `B · X̄`, hence to all of `V_-`.
  have hpderiv_zero (i : d.roots) : MvPolynomial.pderiv i P = 0 := by
    apply (Q_B_equiv red F d hs).injective
    rw [map_zero]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    refine borel_orbit_dense_Vminus red F d (r.formulas red).nonzero
      (Q_B_equiv red F d hs (MvPolynomial.pderiv i P)).property fun b hb => ?_
    rw [Q_B_equiv_eval]
    have hdir_b (w : G.lie) :
        ∑ j : d.roots, ((VminusEquiv red F d hs).symm (mkVminus F w) j) *
          MvPolynomial.aeval ((VminusEquiv red F d hs).symm (mkVminus F (localAd b r.X)))
            (MvPolynomial.pderiv j P) = 0 := by
      let q_b : d.roots → Polynomial K := fun j =>
        Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F (localAd b r.X)) j) +
        Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F w) j) * Polynomial.X
      let w' : G.lie := localAd b⁻¹ w
      let q_0 : d.roots → Polynomial K := fun j =>
        Polynomial.C (x₀ j) +
        Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F w') j) * Polynomial.X
      have hb_eig : ∃ c_b : K, G.adjoint.act b⁻¹ pχ = c_b • pχ := by
        rw [(d.halves red).1, F.T.half_mem] at hb
        obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := hb
        have huU : u ∈ F.U := ⟨(d.halves red).1.symm ▸ F.T.rising_half d.twiceRho hu,
          F.T.rising_unipotent hu⟩
        refine ⟨(character (χ.val + χ.val) t⁻¹ : K), ?_⟩
        rw [mul_inv_rev, G.adjoint.act_mul, AlgHom.comp_apply, ← map_inv, hpχ_T t⁻¹,
          map_smul, hpχ_U u⁻¹ (unipotents_inv huU)]
      obtain ⟨c_b, hcb⟩ := hb_eig
      have hpoly_scale : MvPolynomial.aeval (R := K) q_b P =
          Polynomial.C c_b * MvPolynomial.aeval (R := K) q_0 P := by
        apply Polynomial.funext
        intro t
        have hev_line (u₁ u₂ : G.lie) :
            (MvPolynomial.aeval (R := K) (fun j =>
              Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F u₁) j) +
              Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F u₂) j) * Polynomial.X) P).eval t =
            G.model.atVector (u₁ + t • u₂) pχ := by
          rw [← hP_eq, Q_B_equiv_eval, map_add, map_smul, map_add, map_smul]
          have hcomp : (Polynomial.evalRingHom t).comp
              (MvPolynomial.aeval (R := K) (fun j =>
                Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F u₁) j) +
                Polynomial.C ((VminusEquiv red F d hs).symm (mkVminus F u₂) j) * Polynomial.X)).toRingHom =
              (MvPolynomial.aeval (R := K) (fun j =>
                (VminusEquiv red F d hs).symm (mkVminus F u₁) j +
                t * (VminusEquiv red F d hs).symm (mkVminus F u₂) j)).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro j
              rw [RingHom.comp_apply]
              change Polynomial.eval t (MvPolynomial.aeval _ (X j)) = MvPolynomial.aeval _ (X j)
              rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
                mul_comm t]
          exact RingHom.congr_fun hcomp P
        rw [Polynomial.eval_mul, Polynomial.eval_C, hev_line (localAd b r.X) w, hev_line r.X w']
        have hlin : localAd b r.X + t • w = localAd b (r.X + t • w') := by
          rw [map_add, map_smul, show localAd b w' = w by
            rw [show w' = localAd b⁻¹ w from rfl, ← localAd_mul, mul_inv_cancel, localAd_one]]
        rw [hlin, ← inv_inv b, ← atVector_adjoint_act, hcb, map_smul, smul_eq_mul]
      have hq0_c0 (j : d.roots) : (q_0 j).coeff 0 = x₀ j := by
        simp [q_0, Polynomial.coeff_C_zero]
      have hq0_c1 (j : d.roots) : (q_0 j).coeff 1 = (VminusEquiv red F d hs).symm (mkVminus F w') j := by
        simp [q_0, Polynomial.coeff_C_succ]
      have hqb_c0 (j : d.roots) : (q_b j).coeff 0 =
          (VminusEquiv red F d hs).symm (mkVminus F (localAd b r.X)) j := by
        simp [q_b, Polynomial.coeff_C_zero]
      have hqb_c1 (j : d.roots) : (q_b j).coeff 1 =
          (VminusEquiv red F d hs).symm (mkVminus F w) j := by
        simp [q_b, Polynomial.coeff_C_succ]
      have h0_c1 : (MvPolynomial.aeval (R := K) q_0 P).coeff 1 = 0 := by
        rw [aeval_poly_coeff_one]
        simp_rw [hq0_c0, hq0_c1]
        exact hdP_at_X (mkVminus F w')
      have hb_c1 := congrArg (fun f : Polynomial K => f.coeff 1) hpoly_scale
      rw [Polynomial.coeff_C_mul, h0_c1, mul_zero, aeval_poly_coeff_one] at hb_c1
      simp_rw [hqb_c0, hqb_c1] at hb_c1
      exact hb_c1
    have hsp := hdir_b (p.root i.val i.property).minus.vector
    have hcoord (j : d.roots) :
        (VminusEquiv red F d hs).symm (mkVminus F (p.root i.val i.property).minus.vector) j =
          if j = i then 1 else 0 := by
      have h1 : mkVminus F (p.root i.val i.property).minus.vector =
          VminusEquiv red F d hs (Pi.single (M := fun _ => K) i (1 : K)) := by
        change mkVminus F _ = mkVminus F (∑ j : d.roots, (Pi.single (M := fun _ => K) i (1 : K)) j •
          (p.root j.val j.property).minus.vector)
        congr 1
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same, one_smul]
        intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_smul]
      rw [h1, LinearEquiv.symm_apply_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hcoord] at hsp
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left rfl, one_mul] at hsp
    · exact hsp
    · intro j _ hji; rw [ite_eq_right hji, zero_mul]
  obtain ⟨Q, hQ_sq⟩ := (mvPolynomial_exists_sq_of_pderiv_zero P).mp hpderiv_zero
  let q : G.Q := (Q_B_equiv red F d hs Q).val
  have hq_QB : q ∈ Q_B F := (Q_B_equiv red F d hs Q).property
  have hq_sq : q ^ 2 = pχ := by
    have h1 : (Q_B_equiv red F d hs Q) ^ 2 = Q_B_equiv red F d hs P := by
      rw [← map_pow, hQ_sq]
    simpa [q, hP_eq] using congrArg Subtype.val h1
  have hq_U : ∀ u ∈ F.U, G.adjoint.act u q = q := by
    intro u hu
    apply frobenius_inj G.Q 2
    rw [frobenius_def, frobenius_def, ← map_pow, hq_sq, hpχ_U u hu]
  have hq_T (t : TorusPoints K F.rank) :
      G.adjoint.act (F.T.τ t) q = (character χ.val t : K) • q := by
    apply frobenius_inj G.Q 2
    rw [frobenius_def, frobenius_def, ← map_pow, hq_sq, hpχ_T t, smul_pow, hq_sq,
      ← Units.val_pow_eq_pow_val, sq, ← character_add]
  have hq_X : G.model.atVector r.X q = 1 := by
    apply frobenius_inj K 2
    rw [frobenius_def, frobenius_def, one_pow, ← map_pow, hq_sq, hpχ_X]
  exact ⟨q, (mem_QBUWeight F d χ.val q).mpr ⟨hq_QB, hq_U, hq_T⟩, hq_sq, hq_X⟩

/-- The canonical normalized generator `q_χ ∈ QBU F` for `χ ∈ Λ_K d`. -/
def qbuGenerator (r : d.CascadeParameters) (χ : Λ_K d) : QBU F :=
  ⟨(qbu_exists_generator red F d r χ).choose,
    (qbu_exists_generator red F d r χ).choose_spec.1.1⟩

theorem qbuGenerator_weight (r : d.CascadeParameters) (χ : Λ_K d) :
    (qbuGenerator red F d r χ).val ∈ QBUWeight F d χ.val :=
  (qbu_exists_generator red F d r χ).choose_spec.1

theorem qbuGenerator_sq (r : d.CascadeParameters) (χ : Λ_K d) :
    (qbuGenerator red F d r χ).val ^ 2 = initialForm red F d r χ.property.1 :=
  (qbu_exists_generator red F d r χ).choose_spec.2.1

theorem qbuGenerator_at_X (r : d.CascadeParameters) (χ : Λ_K d) :
    G.model.atVector r.X (qbuGenerator red F d r χ).val = 1 :=
  (qbu_exists_generator red F d r χ).choose_spec.2.2

theorem qbuGenerator_ne_zero (r : d.CascadeParameters) (χ : Λ_K d) :
    (qbuGenerator red F d r χ).val ≠ 0 := by
  intro h0
  have := qbuGenerator_at_X red F d r χ
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem qbuGenerator_homogeneous (r : d.CascadeParameters) (χ : Λ_K d) :
    (qbuGenerator red F d r χ).val.IsHomogeneous (d.degree χ.val / 2).toNat := by
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  exact (qbu_weight_structure red F d r hs he (qbuGenerator_weight red F d r χ)
    (qbuGenerator_ne_zero red F d r χ)).2.2.1

theorem qbuGenerator_even_degree (r : d.CascadeParameters) (χ : Λ_K d) :
    Even (d.degree χ.val) := by
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  exact (qbu_weight_structure red F d r hs he (qbuGenerator_weight red F d r χ)
    (qbuGenerator_ne_zero red F d r χ)).2.1

theorem qbuGenerator_zero (r : d.CascadeParameters) :
    qbuGenerator red F d r 0 = 1 := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  have h1 : (1 : G.Q) ∈ QBUWeight F d 0 := by
    rw [mem_QBUWeight]
    refine ⟨(Q_B F).one_mem, fun u _ => map_one _, fun t => ?_⟩
    rw [map_one, character_zero, Units.val_one, one_smul]
  refine qbu_unique_of_at_X red F d r
    ((QBUWeight F d 0).sub_mem (qbuGenerator_weight red F d r 0) h1) ?_
  rw [map_sub, qbuGenerator_at_X, OneMemClass.coe_one, map_one, sub_self]

theorem qbuGenerator_mul (r : d.CascadeParameters) (χ ψ : Λ_K d) :
    qbuGenerator red F d r χ * qbuGenerator red F d r ψ = qbuGenerator red F d r (χ + ψ) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hprod : (qbuGenerator red F d r χ * qbuGenerator red F d r ψ).val ∈
      QBUWeight F d (χ + ψ).val :=
    ⟨((QBU F).mul_mem (qbuGenerator red F d r χ).property (qbuGenerator red F d r ψ).property),
      d.weight_mul G.adjoint (qbuGenerator_weight red F d r χ).2
        (qbuGenerator_weight red F d r ψ).2⟩
  refine qbu_unique_of_at_X red F d r
    ((QBUWeight F d (χ + ψ).val).sub_mem hprod (qbuGenerator_weight red F d r (χ + ψ))) ?_
  rw [map_sub, Subalgebra.coe_mul, map_mul, qbuGenerator_at_X, qbuGenerator_at_X,
    qbuGenerator_at_X, mul_one, sub_self]

/-- Every element of `QBUWeight F d χ.val` is a scalar multiple of `qbuGenerator χ`. -/
theorem qbu_eq_smul_generator (r : d.CascadeParameters) (χ : Λ_K d) {f : G.Q}
    (hf : f ∈ QBUWeight F d χ.val) :
    f = G.model.atVector r.X f • (qbuGenerator red F d r χ).val := by
  apply sub_eq_zero.mp
  refine qbu_unique_of_at_X red F d r
    ((QBUWeight F d χ.val).sub_mem hf
      ((QBUWeight F d χ.val).smul_mem _ (qbuGenerator_weight red F d r χ))) ?_
  rw [map_sub, map_smul, qbuGenerator_at_X, smul_eq_mul, mul_one, sub_self]

/-- For every `χ ∈ Λ_K d`, `QBUWeight F d χ` is 1-dimensional; outside `Λ_K d`, it is `⊥`. -/
theorem qbu_weight_finrank (r : d.CascadeParameters) (χ : Λ_K d) :
    Module.finrank K (QBUWeight F d χ.val) = 1 := by
  let g : QBUWeight F d χ.val :=
    ⟨(qbuGenerator red F d r χ).val, qbuGenerator_weight red F d r χ⟩
  let e : K ≃ₗ[K] QBUWeight F d χ.val :=
    LinearEquiv.ofLinearMap
      (LinearMap.toSpanSingleton K (QBUWeight F d χ.val) g)
      ((G.model.atVector r.X).toLinearMap.comp (QBUWeight F d χ.val).subtype)
      (LinearMap.ext fun f => Subtype.ext (qbu_eq_smul_generator red F d r χ f.property).symm)
      (LinearMap.ext fun c => by
        change G.model.atVector r.X (c • g.val) = c
        rw [map_smul, qbuGenerator_at_X, smul_eq_mul, mul_one])
  rw [← e.finrank_eq, Module.finrank_self]

theorem qbu_weight_eq_bot_of_not_mem (r : d.CascadeParameters) {χ : F.P} (hχ : χ ∉ Λ_K d) :
    QBUWeight F d χ = ⊥ := by
  let := red.domain
  obtain ⟨p, hs, he⟩ := r.extend red
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  exact hχ (qbu_weight_structure red F d r hs he hf hne).1

/-! ### 4. The `K`-algebra isomorphism `Q_B^U ≃ₐ[K] AddMonoidAlgebra K (Λ_K d)` -/

/-- The `K`-algebra map `AddMonoidAlgebra K (Λ_K d) →ₐ[K] QBU F` sending `monomial χ 1` to `q_χ`. -/
def monoidToQBU (r : d.CascadeParameters) : AddMonoidAlgebra K (Λ_K d) →ₐ[K] QBU F :=
  AddMonoidAlgebra.lift K (QBU F) (Λ_K d)
    { toFun := fun χ => qbuGenerator red F d r χ.toAdd
      map_one' := qbuGenerator_zero red F d r
      map_mul' := fun χ ψ => (qbuGenerator_mul red F d r χ.toAdd ψ.toAdd).symm }

theorem monoidToQBU_single (r : d.CascadeParameters) (χ : Λ_K d) (c : K) :
    monoidToQBU red F d r (AddMonoidAlgebra.single χ c) = c • qbuGenerator red F d r χ := by
  change (AddMonoidAlgebra.lift K (QBU F) (Λ_K d) _) (AddMonoidAlgebra.single χ c) = _
  rw [AddMonoidAlgebra.lift_single]
  rfl

theorem monoidToQBU_bijective (r : d.CascadeParameters) :
    Function.Bijective (monoidToQBU red F d r) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply AddMonoidAlgebra.ext
    ext χ
    change a.coeff χ = 0
    have hsum : a = ∑ μ ∈ a.coeff.support, AddMonoidAlgebra.single μ (a.coeff μ) :=
      a.sum_coeff_single.symm
    have himg : (monoidToQBU red F d r a).val =
        ∑ μ ∈ a.coeff.support, a.coeff μ • (qbuGenerator red F d r μ).val := by
      conv_lhs => rw [hsum, map_sum]
      change (QBU F).val (∑ μ ∈ a.coeff.support, monoidToQBU red F d r (AddMonoidAlgebra.single μ (a.coeff μ))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [monoidToQBU_single]; rfl
    have hproj := congrArg (fun x : G.Q => (d.split G.adjoint.rep).proj χ.val x)
      (himg.symm.trans (congrArg Subtype.val ha))
    rw [ZeroMemClass.coe_zero, map_zero, map_sum] at hproj
    by_cases hχ : χ ∈ a.coeff.support
    · rw [Finset.sum_eq_single_of_mem χ hχ] at hproj
      · rw [map_smul, (d.split G.adjoint.rep).proj_same (qbuGenerator_weight red F d r χ).2] at hproj
        have hev := congrArg (G.model.atVector r.X) hproj
        rwa [map_smul, map_zero, qbuGenerator_at_X, smul_eq_mul, mul_one] at hev
      · intro μ _ hμ
        rw [map_smul, (d.split G.adjoint.rep).proj_other (fun h => hμ (Subtype.ext h.symm))
          (qbuGenerator_weight red F d r μ).2, smul_zero]
    · exact Finsupp.notMem_support_iff.mp hχ
  · let := red.domain
    obtain ⟨p, hs, he⟩ := r.extend red
    intro f
    let s := d.split G.adjoint.rep
    let S := (s.support f.val).filter fun χ => s.proj χ f.val ≠ 0
    have hS_mem (χ : F.P) (hχ : χ ∈ S) : χ ∈ Λ_K d := by
      have hne : s.proj χ f.val ≠ 0 := (Finset.mem_filter.mp hχ).2
      have hw : s.proj χ f.val ∈ QBUWeight F d χ :=
        ⟨QBU_proj_mem F d f.property χ, s.weight_proj χ f.val⟩
      exact (qbu_weight_structure red F d r hs he hw hne).1
    let a : AddMonoidAlgebra K (Λ_K d) :=
      ∑ χ ∈ S.attach, AddMonoidAlgebra.single ⟨χ.val, hS_mem χ.val χ.property⟩
        (G.model.atVector r.X (s.proj χ.val f.val))
    refine ⟨a, ?_⟩
    apply Subtype.ext
    rw [show a = _ from rfl, map_sum]
    change (QBU F).val _ = f.val
    rw [map_sum]
    calc
      ∑ χ ∈ S.attach, (monoidToQBU red F d r
          (AddMonoidAlgebra.single ⟨χ.val, hS_mem χ.val χ.property⟩
            (G.model.atVector r.X (s.proj χ.val f.val)))).val
        = ∑ χ ∈ S.attach, s.proj χ.val f.val := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [monoidToQBU_single]
          have hw : s.proj χ.val f.val ∈ QBUWeight F d χ.val :=
            ⟨QBU_proj_mem F d f.property χ.val, s.weight_proj χ.val f.val⟩
          exact (qbu_eq_smul_generator red F d r ⟨χ.val, hS_mem χ.val χ.property⟩ hw).symm
      _ = ∑ χ ∈ S, s.proj χ f.val := Finset.sum_attach S (fun χ => s.proj χ f.val)
      _ = ∑ χ ∈ s.support f.val, s.proj χ f.val := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun χ hχ hnot => ?_
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hχ, hne⟩)
      _ = f.val := s.sum_proj f.val

/-- **Proposition 10.7, part 2**: Evaluating at `r.X` separately in each weight gives a
`K`-algebra isomorphism `Q_B^U ≃ₐ[K] AddMonoidAlgebra K (Λ_K d)`. -/
def qbuEquiv (r : d.CascadeParameters) : QBU F ≃ₐ[K] AddMonoidAlgebra K (Λ_K d) :=
  (AlgEquiv.ofBijective (monoidToQBU red F d r) (monoidToQBU_bijective red F d r)).symm

theorem qbuEquiv_symm_single (r : d.CascadeParameters) (χ : Λ_K d) (c : K) :
    (qbuEquiv red F d r).symm (AddMonoidAlgebra.single χ c) = c • qbuGenerator red F d r χ :=
  monoidToQBU_single red F d r χ c

theorem qbuEquiv_generator (r : d.CascadeParameters) (χ : Λ_K d) :
    qbuEquiv red F d r (qbuGenerator red F d r χ) = AddMonoidAlgebra.single χ 1 := by
  apply (qbuEquiv red F d r).symm.injective
  rw [AlgEquiv.symm_apply_apply, qbuEquiv_symm_single, one_smul]

theorem qbuEquiv_coeff (r : d.CascadeParameters) (f : QBU F) (χ : Λ_K d) :
    (qbuEquiv red F d r f).coeff χ =
      G.model.atVector r.X ((d.split G.adjoint.rep).proj χ.val f.val) := by
  let a := qbuEquiv red F d r f
  have hf_eq : f = (qbuEquiv red F d r).symm a := ((qbuEquiv red F d r).symm_apply_apply f).symm
  have hsum : a = ∑ μ ∈ a.coeff.support, AddMonoidAlgebra.single μ (a.coeff μ) :=
    a.sum_coeff_single.symm
  have hf_val : f.val = ∑ μ ∈ a.coeff.support, a.coeff μ • (qbuGenerator red F d r μ).val := by
    rw [hf_eq]
    conv_lhs => rw [hsum, map_sum]
    change (QBU F).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [qbuEquiv_symm_single]; rfl
  rw [hf_val, map_sum, map_sum]
  by_cases hχ : χ ∈ a.coeff.support
  · rw [Finset.sum_eq_single_of_mem χ hχ]
    · rw [map_smul, (d.split G.adjoint.rep).proj_same (qbuGenerator_weight red F d r χ).2,
        map_smul, qbuGenerator_at_X, smul_eq_mul, mul_one]
    · intro μ _ hμ
      rw [map_smul, (d.split G.adjoint.rep).proj_other (fun h => hμ (Subtype.ext h.symm))
        (qbuGenerator_weight red F d r μ).2, smul_zero, map_zero]
  · rw [Finsupp.notMem_support_iff.mp hχ]
    symm
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hne : μ ≠ χ := fun h => hχ (h ▸ hμ)
    rw [map_smul, (d.split G.adjoint.rep).proj_other (fun h => hne (Subtype.ext h.symm))
      (qbuGenerator_weight red F d r μ).2, smul_zero, map_zero]

theorem qbuEquiv_weight (r : d.CascadeParameters) (χ : F.P) (f : QBU F) :
    f.val ∈ d.weight G.adjoint.rep χ ↔
      ∀ μ : Λ_K d, μ.val ≠ χ → (qbuEquiv red F d r f).coeff μ = 0 := by
  constructor
  · intro hw μ hne
    rw [qbuEquiv_coeff, (d.split G.adjoint.rep).proj_other hne hw, map_zero]
  · intro hall
    let a := qbuEquiv red F d r f
    have hf_eq : f = (qbuEquiv red F d r).symm a := ((qbuEquiv red F d r).symm_apply_apply f).symm
    have hsum : a = ∑ μ ∈ a.coeff.support, AddMonoidAlgebra.single μ (a.coeff μ) :=
      a.sum_coeff_single.symm
    have hf_val : f.val = ∑ μ ∈ a.coeff.support, a.coeff μ • (qbuGenerator red F d r μ).val := by
      rw [hf_eq]
      conv_lhs => rw [hsum, map_sum]
      change (QBU F).val _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [qbuEquiv_symm_single]; rfl
    rw [hf_val]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hμeq : μ.val = χ := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hμ (hall μ hne)
    rw [← hμeq]
    exact (d.weight G.adjoint.rep μ.val).smul_mem _ (qbuGenerator_weight red F d r μ).2

end MonoidAlgebra

end
end CharTwo.Highest
