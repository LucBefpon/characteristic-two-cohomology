import CharTwo.ExampleGL2
import CharTwo.SymbolPGL
import CharTwo.SymbolSL
import CharTwo.SymbolSLOrder
import CharTwo.Contraction
import CharTwo.LocalDoubling

/-!
# Infinitesimal derivations and Tate pullbacks in Example 10.3 (`ex:sl2`)

Formalizes `degrees.tex`, lines 200–216, over every characteristic-two field `K`:
1. On the reduced restricted nullcone `k[N_{SL₂}]`, every function is uniquely
   `P(u, v) + h Q(u, v)`; the root vectors act as `v ∂_h` and `u ∂_h` and the
   diagonal acts trivially, so Lie invariance is `Q = 0`.
2. On `k[N_{GL₂}]`, the root vectors still act as `v ∂_h` and `u ∂_h`, the central
   scalar acts trivially, and the diagonal matrix `E₁₁` acts as the Euler derivation
   `u ∂_u + v ∂_v`, leaving precisely the even polynomials `K[u², uv, v²]`.
3. On the plane `k[N_{PGL₂}] ≃ K[u, v]` (`w = 0`), both root vectors act trivially
   and only the Euler derivation `u ∂_u + v ∂_v` remains.
4. On the group side, `b, c` have nontrivial `μ₂`-character, while both
   `T_{GL₂}` and `T_{PGL₂}` pull back into `T_{SL₂} ≃ K[b, c]` with exact image
   `K[b², bc, c²]` and symbols `u², uv, v²`.
-/
namespace CharTwo.Highest
open AffineGroup MvPolynomial Symbol
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] [CharP K 2]

section GeneralDeriv

variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (G : AffineGroup K A)

/-- The Lie derivation on the reduced nullcone is induced by the adjoint
derivation on `G.Q`. -/
theorem coneDeriv_restrict (s : G.Smooth) (v : G.lie) (p : G.Q) :
    (G.coneAction s).deriv v (G.polyD.restrict p) =
      G.polyD.restrict (G.adjoint.deriv v p) :=
  AlgebraAction.Equivariant.on_rep (G.cone_equivariant s) v.val p

/-- Contraction by `v : G.lie` evaluates linear jets at `v`. -/
theorem contract_linearJet (v : G.lie) (a : A) :
    G.contract v (G.linearJet a) = algebraMap K G.Q (v.val.lin a) :=
  LinearMap.congr_fun (G.contract_linear v) a

/-- Construct a Lie algebra element from a `K`-algebra map `G.Q →ₐ[K] K`. -/
def lieOfPoint (p : G.Q →ₐ[K] K) : G.lie :=
  ⟨Dual.ofLin G (G.vector p), by
    intro a b
    have h := G.vector_derives p a b
    simpa only [Dual.lin_ofLin, Point.one_eval, Algebra.algebraMap_self_apply] using h⟩

theorem lieOfPoint_lin (p : G.Q →ₐ[K] K) (a : A) :
    (lieOfPoint G p).val.lin a = p (G.linearJet a) := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem deriv_linear_comb {B : Type} [CommRing B] [Algebra K B]
    (X : G.AlgebraAction B) (v₁ v₂ : G.lie) (c₁ c₂ : K) (x : B) :
    X.deriv (c₁ • v₁ + c₂ • v₂) x = c₁ • X.deriv v₁ x + c₂ • X.deriv v₂ x := by
  change X.rep.action (c₁ • v₁.val + c₂ • v₂.val) x = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rfl

/-- The Euler derivation `u ∂_u + v ∂_v` on the polynomial plane `K[u, v]`. -/
def eulerDeriv (K : Type) [Field K] : Derivation K (SL2.P K) (SL2.P K) :=
  MvPolynomial.mkDerivation K (fun i : Fin 2 => (X i : SL2.P K))

theorem eulerDeriv_X (K : Type) [Field K] (i : Fin 2) :
    eulerDeriv K (X i) = X i :=
  MvPolynomial.mkDerivation_X K _ i

theorem eulerDeriv_eq_pderiv (K : Type) [Field K] (p : SL2.P K) :
    eulerDeriv K p = X 0 * pderiv 0 p + X 1 * pderiv 1 p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap,
      Derivation.map_algebraMap, mul_zero, mul_zero, add_zero]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
    ring
  | mul_X f i hf =>
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, eulerDeriv_X, hf]
    fin_cases i
    · have h0 : pderiv (0 : Fin 2) (X (0 : Fin 2) : SL2.P K) = 1 := pderiv_X_self 0
      have h1 : pderiv (1 : Fin 2) (X (0 : Fin 2) : SL2.P K) = 0 :=
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)
      change f * X 0 + X 0 * (X 0 * pderiv 0 f + X 1 * pderiv 1 f) =
        X 0 * (f * pderiv 0 (X 0) + X 0 * pderiv 0 f) +
        X 1 * (f * pderiv 1 (X 0) + X 0 * pderiv 1 f)
      rw [h0, h1]; ring
    · have h0 : pderiv (0 : Fin 2) (X (1 : Fin 2) : SL2.P K) = 0 :=
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)
      have h1 : pderiv (1 : Fin 2) (X (1 : Fin 2) : SL2.P K) = 1 := pderiv_X_self 1
      change f * X 1 + X 1 * (X 0 * pderiv 0 f + X 1 * pderiv 1 f) =
        X 0 * (f * pderiv 0 (X 1) + X 1 * pderiv 0 f) +
        X 1 * (f * pderiv 1 (X 1) + X 1 * pderiv 1 f)
      rw [h0, h1]; ring

theorem eulerDeriv_monomial (K : Type) [Field K] (d : Fin 2 →₀ ℕ) (c : K) :
    eulerDeriv K (monomial d c) = ((d 0 + d 1 : ℕ) : K) • monomial d c := by
  have hm : monomial d c = C c * X 0 ^ (d 0) * X 1 ^ (d 1) := by
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hd]
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
      mul_one, mul_one]
  have hpow (i : Fin 2) (n : ℕ) :
      eulerDeriv K ((X i : SL2.P K) ^ n) = (n : K) • (X i : SL2.P K) ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero, zero_smul]
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, eulerDeriv_X, smul_eq_mul, smul_eq_mul,
        Nat.cast_succ, add_smul, one_smul]
      simp only [Algebra.smul_def, map_natCast]
      ring
  rw [hm, Derivation.leibniz, Derivation.leibniz, C_eq_algebraMap, Derivation.map_algebraMap,
    smul_zero, add_zero, hpow, hpow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.smul_def, Nat.cast_add, map_add, map_natCast]
  ring

private theorem mem_E_iff_even_degree (K : Type) [Field K] (p : SL2.P K) :
    p ∈ PGL2.E K ↔ ∀ d ∈ p.support, Even (d 0 + d 1) := by
  classical
  constructor
  · intro hp
    change p ∈ Algebra.adjoin K {PGL2.U K ^ 2, PGL2.U K * PGL2.V K, PGL2.V K ^ 2} at hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | hx
      · intro d hd
        have h : PGL2.U K ^ 2 = monomial (Finsupp.single 0 2) (1 : K) := by
          rw [PGL2.U, X_pow_eq_monomial]
        rw [h, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
        subst hd; simp
      · intro d hd
        have h : PGL2.U K * PGL2.V K = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : K) := by
          rw [PGL2.U, PGL2.V, X, X, monomial_mul_monomial, mul_one]
        rw [h, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
        subst hd; simp
      · rw [Set.mem_singleton_iff.mp hx]
        intro d hd
        have h : PGL2.V K ^ 2 = monomial (Finsupp.single 1 2) (1 : K) := by
          rw [PGL2.V, X_pow_eq_monomial]
        rw [h, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
        subst hd; simp
    | algebraMap c =>
      intro d hd
      rw [← C_eq_algebraMap, C_apply] at hd
      by_cases hc : c = 0
      · subst hc; simp at hd
      · rw [support_monomial, ite_eq_right hc, Finset.mem_singleton] at hd
        subst hd; simp
    | add a b _ _ ha hb =>
      intro d hd
      rcases Finset.mem_union.mp (support_add hd) with h | h
      · exact ha d h
      · exact hb d h
    | mul a b _ _ ha hb =>
      intro d hd
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
      have heu := ha u hu
      have hev := hb v hv
      simp only [Finsupp.add_apply]
      rw [show u 0 + v 0 + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1) by omega]
      exact heu.add hev
  · intro h
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    have hev := h d hd
    have hmon : monomial d (p.coeff d) = C (p.coeff d) * X 0 ^ (d 0) * X 1 ^ (d 1) := by
      have hdeq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
        ext j; fin_cases j <;> simp
      conv_lhs => arg 1; rw [hdeq]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
        mul_one, mul_one]
    rw [hmon, mul_assoc, C_eq_algebraMap]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    rcases Nat.even_or_odd (d 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : Even (d 1) := by
        obtain ⟨m, hm⟩ := hev
        exact ⟨m - k, by omega⟩
      obtain ⟨l, hl⟩ := h1
      rw [hk, hl, ← two_mul, ← two_mul, pow_mul, pow_mul]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (PGL2.UU K) k)
        (Subalgebra.pow_mem _ (PGL2.VV K) l)
    · have h1 : Odd (d 1) := by
        obtain ⟨m, hm⟩ := hev
        exact ⟨m - k - 1, by omega⟩
      obtain ⟨l, hl⟩ := h1
      rw [hk, hl, pow_succ, pow_succ, pow_mul, pow_mul, mul_mul_mul_comm]
      exact Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (PGL2.UU K) k)
          (Subalgebra.pow_mem _ (PGL2.VV K) l))
        (PGL2.UV K)

/-- In characteristic two, `eulerDeriv` kills a polynomial in `K[u, v]` iff all
monomials have even total degree (i.e., it lies in `K[u², uv, v²]`). -/
theorem eulerDeriv_eq_zero_iff (K : Type) [Field K] [CharP K 2] (p : SL2.P K) :
    eulerDeriv K p = 0 ↔ p ∈ PGL2.E K := by
  have hcoeff (d : Fin 2 →₀ ℕ) :
      (eulerDeriv K p).coeff d = ((d 0 + d 1 : ℕ) : K) * p.coeff d := by
    conv_lhs => rw [p.as_sum, map_sum]
    rw [coeff_sum]
    simp only [eulerDeriv_monomial, coeff_smul, coeff_monomial, smul_eq_mul]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      rw [ite_eq_right hbd, mul_zero]
    · intro hd
      rw [ite_eq_left rfl, Finsupp.notMem_support_iff.mp hd, mul_zero]
  rw [mem_E_iff_even_degree]
  constructor
  · intro h d hd
    have hc := hcoeff d
    rw [h] at hc
    change (0 : K) = _ at hc
    have h2 : ((d 0 + d 1 : ℕ) : K) = 0 :=
      (mul_eq_zero.mp hc.symm).resolve_right (MvPolynomial.mem_support_iff.mp hd)
    exact even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 _).mp h2)
  · intro h
    apply MvPolynomial.ext
    intro d
    rw [hcoeff]
    change _ = (0 : K)
    by_cases hd : d ∈ p.support
    · have h2 : ((d 0 + d 1 : ℕ) : K) = 0 :=
        (CharP.cast_eq_zero_iff K 2 _).mpr (even_iff_two_dvd.mp (h d hd))
      rw [h2, zero_mul]
    · rw [Finsupp.notMem_support_iff.mp hd, mul_zero]

end GeneralDeriv

/-! ### 1. `SL₂` cone normal form and Lie derivations -/

section SL2Deriv

/-- Normal form `P(u, v) + h * Q(u, v)` on `(SL2.group K).Cone`. -/
def sl2ConeForm (P Q : SL2.P K) : (SL2.group K).Cone :=
  (SL2.group K).polyD.restrict
    (aeval ![SL2.u K, SL2.v K] P + SL2.h K * aeval ![SL2.u K, SL2.v K] Q)

omit [CharP K 2] in
private theorem sl2_double_pair_zero {p q : SL2.P K}
    (h : Local.Pairs.double (Fin 2) K p + (X 0 * X 1) * Local.Pairs.double (Fin 2) K q = 0) :
    p = 0 ∧ q = 0 := by
  classical
  have hmem (r : SL2.P K) : Local.Pairs.double (Fin 2) K r ∈
      Algebra.adjoin K (Set.range fun j : Fin 2 => (X j : SL2.P K) ^ 2) := by
    induction r using MvPolynomial.induction_on with
    | C c => rw [Local.Pairs.double_C, C_eq_algebraMap]; exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul_X a j ha =>
      rw [map_mul, Local.Pairs.double_X]
      exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨j, rfl⟩)
  have heven_sub (x : SL2.P K)
      (hx : x ∈ Algebra.adjoin K (Set.range fun j : Fin 2 => (X j : SL2.P K) ^ 2)) :
      ∀ d ∈ x.support, ∀ i : Fin 2, Even (d i) := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro d hd i
      dsimp only at hd
      rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
      subst hd
      by_cases hij : j = i
      · subst hij; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact ⟨0, rfl⟩
    | algebraMap c =>
      intro d hd i
      rw [← C_eq_algebraMap, C_apply] at hd
      by_cases hc : c = 0
      · subst hc; simp at hd
      · rw [support_monomial, ite_eq_right hc, Finset.mem_singleton] at hd
        subst hd; simp
    | add a b _ _ ha hb =>
      intro d hd i
      rcases Finset.mem_union.mp (support_add hd) with h | h
      · exact ha d h i
      · exact hb d h i
    | mul a b _ _ ha hb =>
      intro d hd i
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
      simp only [Finsupp.add_apply]
      exact (ha u hu i).add (hb v hv i)
  have heven (r : SL2.P K) (d : Fin 2 →₀ ℕ) (hd : d ∈ (Local.Pairs.double (Fin 2) K r).support)
      (i : Fin 2) : Even (d i) :=
    heven_sub _ (hmem r) d hd i
  have hp0 : p = 0 := by
    apply Local.Pairs.double_injective
    rw [map_zero]
    apply MvPolynomial.ext
    intro d
    change _ = (0 : K)
    by_cases he : Even (d 0)
    · have hc := congrArg (fun f : SL2.P K => f.coeff d) h
      change (Local.Pairs.double (Fin 2) K p).coeff d +
        ((X 0 * X 1 : SL2.P K) * Local.Pairs.double (Fin 2) K q).coeff d = 0 at hc
      have hodd : ((X 0 * X 1 : SL2.P K) * Local.Pairs.double (Fin 2) K q).coeff d = 0 := by
        have hm : (X 0 * X 1 : SL2.P K) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
          rw [X, X, monomial_mul_monomial, mul_one]
        rw [hm, coeff_monomial_mul']
        split
        · next hle =>
          rw [one_mul]
          by_contra hnz
          have hsub := heven q _ (MvPolynomial.mem_support_iff.mpr hnz) 0
          have h0_le : 1 ≤ d 0 := by simpa using hle 0
          have hsub0 :
              (d - (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ))) 0 =
                d 0 - 1 := by
            simp
          rw [hsub0] at hsub
          obtain ⟨k, hk⟩ := he
          obtain ⟨m, hm'⟩ := hsub
          omega
        · rfl
      rw [hodd, add_zero] at hc
      exact hc
    · by_contra hnz
      exact he (heven p d (MvPolynomial.mem_support_iff.mpr hnz) 0)
  have hq0 : q = 0 := by
    rw [hp0, map_zero, zero_add] at h
    apply Local.Pairs.double_injective
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
  exact ⟨hp0, hq0⟩

/-- Every function on `N_{SL₂}` is uniquely `P(u, v) + h Q(u, v)`. -/
theorem sl2_cone_unique_form (z : (SL2.group K).Cone) :
    ∃! pq : SL2.P K × SL2.P K, z = sl2ConeForm K pq.1 pq.2 := by
  have hex : ∃ pq : SL2.P K × SL2.P K, z = sl2ConeForm K pq.1 pq.2 := by
    obtain ⟨x, rfl⟩ := (SL2.group K).polyD.restrict_surjective z
    obtain ⟨f, rfl⟩ := (SL2.cotangent K).surjective x
    change ∃ pq : SL2.P K × SL2.P K,
      (SL2.group K).polyD.restrict (SL2.tangentMap K f) = sl2ConeForm K pq.1 pq.2
    induction f using MvPolynomial.induction_on with
    | C r =>
      refine ⟨(C r, 0), ?_⟩
      simp only [sl2ConeForm, map_zero, mul_zero, add_zero, C_eq_algebraMap, AlgHom.commutes]
    | add f g hf hg =>
      obtain ⟨⟨p₁, q₁⟩, h₁⟩ := hf
      obtain ⟨⟨p₂, q₂⟩, h₂⟩ := hg
      refine ⟨(p₁ + p₂, q₁ + q₂), ?_⟩
      simp only [sl2ConeForm, map_add, h₁, h₂, mul_add]
      ring
    | mul_X f i hf =>
      obtain ⟨⟨p, q⟩, h₁⟩ := hf
      rw [map_mul, map_mul, h₁]
      fin_cases i
      · refine ⟨(q * (X 0 * X 1), p), ?_⟩
        change sl2ConeForm K p q * (SL2.group K).polyD.restrict (SL2.tangentMap K (X 0)) = _
        rw [SL2.tangentMap_h]
        have hu0 : aeval ![SL2.u K, SL2.v K] (X 0 : SL2.P K) = SL2.u K := aeval_X _ 0
        have hv1 : aeval ![SL2.u K, SL2.v K] (X 1 : SL2.P K) = SL2.v K := aeval_X _ 1
        simp only [sl2ConeForm, map_add, map_mul, hu0, hv1]
        have hsq := (SL2.square_on_cone K).symm
        calc
          ((SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] p) +
              (SL2.group K).polyD.restrict (SL2.h K) *
                (SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] q)) *
            (SL2.group K).polyD.restrict (SL2.h K)
              = (SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] q) *
                  ((SL2.group K).polyD.restrict (SL2.h K) ^ 2) +
                (SL2.group K).polyD.restrict (SL2.h K) *
                  (SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] p) := by ring
          _ = _ := by rw [hsq]
      · refine ⟨(p * X 0, q * X 0), ?_⟩
        change sl2ConeForm K p q * (SL2.group K).polyD.restrict (SL2.tangentMap K (X 1)) = _
        rw [SL2.tangentMap_u]
        have hu0 : aeval ![SL2.u K, SL2.v K] (X 0 : SL2.P K) = SL2.u K := aeval_X _ 0
        simp only [sl2ConeForm, map_add, map_mul, hu0]
        ring
      · refine ⟨(p * X 1, q * X 1), ?_⟩
        change sl2ConeForm K p q * (SL2.group K).polyD.restrict (SL2.tangentMap K (X 2)) = _
        rw [SL2.tangentMap_v]
        have hv1 : aeval ![SL2.u K, SL2.v K] (X 1 : SL2.P K) = SL2.v K := aeval_X _ 1
        simp only [sl2ConeForm, map_add, map_mul, hv1]
        ring
  obtain ⟨⟨p, q⟩, hpq⟩ := hex
  refine ⟨(p, q), hpq, ?_⟩
  rintro ⟨p', q'⟩ hpq'
  have heq : sl2ConeForm K (p - p') (q - q') = 0 := by
    have hdiff : sl2ConeForm K p q - sl2ConeForm K p' q' = 0 := by
      rw [← hpq, ← hpq', sub_self]
    rw [← hdiff]
    simp only [sl2ConeForm, map_sub, map_add, map_mul]
    ring
  let φ : (SL2.group K).Cone →ₐ[K] SL2.P K :=
    SL2.coneAt K ![X 0 * X 1, X 0 ^ 2, X 1 ^ 2] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, twice K])
  have hφ_uv (r : SL2.P K) :
      φ ((SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] r)) =
        Local.Pairs.double (Fin 2) K r := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [Local.Pairs.double_C, C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha, Local.Pairs.double_X]
      congr 1
      fin_cases i
      · change φ ((SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] (X 0))) = X 0 ^ 2
        rw [aeval_X, Matrix.cons_val_zero]
        exact SL2.atMatrix_u K _
      · change φ ((SL2.group K).polyD.restrict (aeval ![SL2.u K, SL2.v K] (X 1))) = X 1 ^ 2
        rw [aeval_X, Matrix.cons_val_one]
        exact SL2.atMatrix_v K _
  have hφ_h : φ ((SL2.group K).polyD.restrict (SL2.h K)) = X 0 * X 1 := SL2.atMatrix_h K _
  have h0 : Local.Pairs.double (Fin 2) K (p - p') +
      (X 0 * X 1) * Local.Pairs.double (Fin 2) K (q - q') = 0 := by
    have h := congrArg φ heq
    rw [map_zero, sl2ConeForm, map_add, map_mul, map_add, map_mul, hφ_uv, hφ_h, hφ_uv] at h
    exact h
  obtain ⟨hp0, hq0⟩ := sl2_double_pair_zero K h0
  exact Prod.ext (sub_eq_zero.mp hp0).symm (sub_eq_zero.mp hq0).symm

/-- Explicit Lie algebra elements of `sl₂`: `sl2Vec ![h, u, v]`. -/
def sl2Vec (y : Fin 3 → K) : (SL2.group K).lie :=
  lieOfPoint (SL2.group K) (SL2.atMatrix K y)

def sl2_H : (SL2.group K).lie := sl2Vec K ![1, 0, 0]
def sl2_e : (SL2.group K).lie := sl2Vec K ![0, 1, 0]
def sl2_f : (SL2.group K).lie := sl2Vec K ![0, 0, 1]

theorem sl2_lie_decomp (w : (SL2.group K).lie) :
    w = w.val.lin (SL2.a K) • sl2_H K + w.val.lin (SL2.b K) • sl2_e K +
      w.val.lin (SL2.c K) • sl2_f K := by
  apply Subtype.ext
  apply Dual.ext
  intro z
  have hw : DerivesAt (1 : (SL2.group K).Point K) w.val.lin := fun x y => by
    simpa only [Point.one_eval, Algebra.algebraMap_self_apply] using w.property x y
  let L : SL2.Coord K →ₗ[K] K :=
    w.val.lin (SL2.a K) • (sl2_H K).val.lin +
    w.val.lin (SL2.b K) • (sl2_e K).val.lin +
    w.val.lin (SL2.c K) • (sl2_f K).val.lin
  have hs : DerivesAt (1 : (SL2.group K).Point K) L := fun x y => by
    have h1 := (sl2_H K).property x y
    have h2 := (sl2_e K).property x y
    have h3 := (sl2_f K).property x y
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Point.one_eval, Algebra.algebraMap_self_apply, h1, h2, h3]
    ring
  have h := DFunLike.congr_fun
    (SL2.jet_ext K (p := (SL2.group K).ofVector w.val.lin) (q := (SL2.group K).ofVector L)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          sl2_H, sl2_e, sl2_f, sl2Vec, lieOfPoint_lin, SL2.atMatrix_h]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          sl2_H, sl2_e, sl2_f, sl2Vec, lieOfPoint_lin, SL2.atMatrix_u]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          sl2_H, sl2_e, sl2_f, sl2Vec, lieOfPoint_lin, SL2.atMatrix_v]
        simp))
    ((SL2.group K).linearJet z)
  rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs] at h
  exact h

theorem sl2_adjoint_deriv (y : Fin 3 → K) :
    (SL2.group K).adjoint.deriv (sl2Vec K y) (SL2.h K) = y 1 • SL2.v K + y 2 • SL2.u K ∧
    (SL2.group K).adjoint.deriv (sl2Vec K y) (SL2.u K) = 0 ∧
    (SL2.group K).adjoint.deriv (sl2Vec K y) (SL2.v K) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SL2.h, (SL2.group K).infinitesimal_linear, ← SL2.h, SL2.d_h, map_add,
      pow_two, Derivation.leibniz, smul_eq_mul, twice K,
      zero_add, Derivation.leibniz, smul_eq_mul,
      contract_linearJet, contract_linearJet, sl2Vec, lieOfPoint_lin, lieOfPoint_lin,
      SL2.atMatrix_u, SL2.atMatrix_v]
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  · rw [SL2.u, (SL2.group K).infinitesimal_linear, ← SL2.u, SL2.d_u, map_zero]
  · rw [SL2.v, (SL2.group K).infinitesimal_linear, ← SL2.v, SL2.d_v, map_zero]

private theorem sl2ConeForm_eq_zero {P Q : SL2.P K} (h : sl2ConeForm K P Q = 0) :
    P = 0 ∧ Q = 0 := by
  have h0 : sl2ConeForm K 0 0 = 0 := by simp [sl2ConeForm]
  obtain ⟨_, _, huniq⟩ := sl2_cone_unique_form K 0
  have h1 := huniq (P, Q) h.symm
  have h2 := huniq (0, 0) h0.symm
  exact Prod.ext_iff.mp (h1.trans h2.symm)

private theorem sl2_cone_derivs_of_smooth (s : (SL2.group K).Smooth) (P Q : SL2.P K) :
    ((SL2.group K).coneAction s).deriv (sl2_e K) (sl2ConeForm K P Q) =
      (SL2.group K).polyD.restrict (SL2.v K) * sl2ConeForm K Q 0 ∧
    ((SL2.group K).coneAction s).deriv (sl2_f K) (sl2ConeForm K P Q) =
      (SL2.group K).polyD.restrict (SL2.u K) * sl2ConeForm K Q 0 ∧
    ((SL2.group K).coneAction s).deriv (sl2_H K) (sl2ConeForm K P Q) = 0 := by
  have kill_uv (y : Fin 3 → K) (r : SL2.P K) :
      (SL2.group K).adjoint.deriv (sl2Vec K y) (aeval ![SL2.u K, SL2.v K] r) = 0 := by
    induction r using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a i ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      fin_cases i
      · change aeval ![SL2.u K, SL2.v K] a •
          (SL2.group K).adjoint.deriv (sl2Vec K y) (aeval ![SL2.u K, SL2.v K] (X 0)) = 0
        rw [aeval_X, Matrix.cons_val_zero, (sl2_adjoint_deriv K y).2.1, smul_zero]
      · change aeval ![SL2.u K, SL2.v K] a •
          (SL2.group K).adjoint.deriv (sl2Vec K y) (aeval ![SL2.u K, SL2.v K] (X 1)) = 0
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, (sl2_adjoint_deriv K y).2.2, smul_zero]
  have on_form (y : Fin 3 → K) :
      ((SL2.group K).coneAction s).deriv (sl2Vec K y) (sl2ConeForm K P Q) =
        (SL2.group K).polyD.restrict
          ((y 1 • SL2.v K + y 2 • SL2.u K) * aeval ![SL2.u K, SL2.v K] Q) := by
    rw [sl2ConeForm, coneDeriv_restrict, map_add, kill_uv, zero_add, Derivation.leibniz,
      kill_uv, smul_zero, zero_add, smul_eq_mul, mul_comm, (sl2_adjoint_deriv K y).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [sl2_e, on_form]
    simp [sl2ConeForm, map_mul]
  · rw [sl2_f, on_form]
    simp [sl2ConeForm, map_mul]
  · rw [sl2_H, on_form]
    simp

/-- On `N_{SL₂}`, the upper root vector acts by `v ∂_h`, the lower root vector acts
by `u ∂_h`, and the diagonal vector acts trivially. -/
theorem sl2_cone_derivs (P Q : SL2.P K) :
    ((SL2.group K).coneAction (SL2.reductive K).smooth).deriv (sl2_e K) (sl2ConeForm K P Q) =
      (SL2.group K).polyD.restrict (SL2.v K) * sl2ConeForm K Q 0 ∧
    ((SL2.group K).coneAction (SL2.reductive K).smooth).deriv (sl2_f K) (sl2ConeForm K P Q) =
      (SL2.group K).polyD.restrict (SL2.u K) * sl2ConeForm K Q 0 ∧
    ((SL2.group K).coneAction (SL2.reductive K).smooth).deriv (sl2_H K) (sl2ConeForm K P Q) = 0 :=
  sl2_cone_derivs_of_smooth K (SL2.reductive K).smooth P Q

private theorem sl2_cone_lieInvariants_iff_of_smooth (s : (SL2.group K).Smooth) (P Q : SL2.P K) :
    sl2ConeForm K P Q ∈ ((SL2.group K).coneAction s).lieInvariants ↔ Q = 0 := by
  constructor
  · intro h
    have he := h (sl2_e K)
    rw [(sl2_cone_derivs_of_smooth K s P Q).1] at he
    have hform : (SL2.group K).polyD.restrict (SL2.v K) * sl2ConeForm K Q 0 =
        sl2ConeForm K (X 1 * Q) 0 := by
      have hv1 : aeval ![SL2.u K, SL2.v K] (X 1 : SL2.P K) = SL2.v K := by
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [sl2ConeForm, map_zero, mul_zero, add_zero, map_mul, hv1]
    rw [hform] at he
    have hXQ : X 1 * Q = 0 := (sl2ConeForm_eq_zero K he).1
    exact (mul_eq_zero.mp hXQ).resolve_left (X_ne_zero 1)
  · rintro rfl w
    rw [sl2_lie_decomp K w]
    have h1 := sl2_cone_derivs_of_smooth K s P 0
    have hz : sl2ConeForm K 0 0 = 0 := by simp [sl2ConeForm]
    have hlin := deriv_linear_comb (SL2.group K) ((SL2.group K).coneAction s)
    have ha :
        ((SL2.group K).coneAction s).deriv
          (w.val.lin (SL2.a K) • sl2_H K + w.val.lin (SL2.b K) • sl2_e K +
            w.val.lin (SL2.c K) • sl2_f K) (sl2ConeForm K P 0) =
        (1 : K) • ((SL2.group K).coneAction s).deriv
          (w.val.lin (SL2.a K) • sl2_H K + w.val.lin (SL2.b K) • sl2_e K) (sl2ConeForm K P 0) +
        w.val.lin (SL2.c K) • ((SL2.group K).coneAction s).deriv
          (sl2_f K) (sl2ConeForm K P 0) := by
      rw [← hlin, one_smul]
    change ((SL2.group K).coneAction s).deriv _ (sl2ConeForm K P 0) = 0
    rw [ha, hlin, h1.1, h1.2.1, h1.2.2, hz]
    simp

/-- On `N_{SL₂}`, infinitesimal invariance of `P(u, v) + h Q(u, v)` means `Q = 0`. -/
theorem sl2_cone_lieInvariants_iff (P Q : SL2.P K) :
    sl2ConeForm K P Q ∈
        ((SL2.group K).coneAction (SL2.reductive K).smooth).lieInvariants ↔
      Q = 0 :=
  sl2_cone_lieInvariants_iff_of_smooth K (SL2.reductive K).smooth P Q

end SL2Deriv

/-! ### 2. `GL₂` cone normal form and Lie derivations -/

section GL2Deriv

attribute [local instance] GL2.finite_type

/-- Normal form `P(u, v) + h₁ Q(u, v)` on `(GL2.group K).Cone`. -/
def gl2ConeForm (P Q : SL2.P K) : (GL2.group K).Cone :=
  GL2.res K (aeval ![GL2.u K, GL2.v K] P + GL2.h₁ K * aeval ![GL2.u K, GL2.v K] Q)

theorem gl2ConeForm_toSL (P Q : SL2.P K) :
    GL2.coneToSL K (gl2ConeForm K P Q) = sl2ConeForm K P Q := by
  have huv (r : SL2.P K) :
      (GL2.toSL K).pullQ (aeval ![GL2.u K, GL2.v K] r) = aeval ![SL2.u K, SL2.v K] r := by
    induction r using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1
      fin_cases i
      · change (GL2.toSL K).pullQ (aeval ![GL2.u K, GL2.v K] (X 0)) =
          aeval ![SL2.u K, SL2.v K] (X 0)
        rw [aeval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_zero, GL2.toSL_pullQ_u]
      · change (GL2.toSL K).pullQ (aeval ![GL2.u K, GL2.v K] (X 1)) =
          aeval ![SL2.u K, SL2.v K] (X 1)
        rw [aeval_X, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_zero, GL2.toSL_pullQ_v]
  rw [gl2ConeForm, GL2.coneToSL_apply, Hom.pullN_restrict, map_add, map_mul,
    GL2.toSL_pullQ_h₁, huv, huv]
  rfl

/-- Every function on `N_{GL₂}` is uniquely `P(u, v) + h Q(u, v)`. -/
theorem gl2_cone_unique_form (z : (GL2.group K).Cone) :
    ∃! pq : SL2.P K × SL2.P K, z = gl2ConeForm K pq.1 pq.2 := by
  obtain ⟨pq, hpq, huniq⟩ := sl2_cone_unique_form K (GL2.coneToSL K z)
  refine ⟨pq, (GL2.coneToSL K).injective (hpq.trans (gl2ConeForm_toSL K pq.1 pq.2).symm), ?_⟩
  intro pq' hpq'
  exact huniq pq' (by rw [hpq', gl2ConeForm_toSL])

/-- Explicit Lie algebra elements of `gl₂`: `gl2Vec ![h₁, u, v, h₂]`. -/
def gl2Vec (y : Fin 4 → K) : (GL2.group K).lie :=
  lieOfPoint (GL2.group K) (GL2.atMatrix K y)

def gl2_E11 : (GL2.group K).lie := gl2Vec K ![1, 0, 0, 0]
def gl2_e : (GL2.group K).lie := gl2Vec K ![0, 1, 0, 0]
def gl2_f : (GL2.group K).lie := gl2Vec K ![0, 0, 1, 0]
def gl2_I : (GL2.group K).lie := gl2Vec K ![1, 0, 0, 1]

theorem gl2_lie_decomp (w : (GL2.group K).lie) :
    w = (w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • gl2_E11 K +
      w.val.lin (GL2.b K) • gl2_e K +
      w.val.lin (GL2.c K) • gl2_f K +
      w.val.lin (GL2.e K) • gl2_I K := by
  apply Subtype.ext
  apply Dual.ext
  intro z
  have hw : DerivesAt (1 : (GL2.group K).Point K) w.val.lin := fun x y => by
    simpa only [Point.one_eval, Algebra.algebraMap_self_apply] using w.property x y
  let L : GL2.Coord K →ₗ[K] K :=
    (w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • (gl2_E11 K).val.lin +
    w.val.lin (GL2.b K) • (gl2_e K).val.lin +
    w.val.lin (GL2.c K) • (gl2_f K).val.lin +
    w.val.lin (GL2.e K) • (gl2_I K).val.lin
  have hs : DerivesAt (1 : (GL2.group K).Point K) L := fun x y => by
    have h1 := (gl2_E11 K).property x y
    have h2 := (gl2_e K).property x y
    have h3 := (gl2_f K).property x y
    have h4 := (gl2_I K).property x y
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Point.one_eval, Algebra.algebraMap_self_apply, h1, h2, h3, h4]
    ring
  have h := DFunLike.congr_fun
    (GL2.jet_ext K (p := (GL2.group K).ofVector w.val.lin) (q := (GL2.group K).ofVector L)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          gl2_E11, gl2_e, gl2_f, gl2_I, gl2Vec, lieOfPoint_lin, GL2.atMatrix_h₁]
        simp only [Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
        rw [add_assoc, twice K, add_zero])
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          gl2_E11, gl2_e, gl2_f, gl2_I, gl2Vec, lieOfPoint_lin, GL2.atMatrix_u]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          gl2_E11, gl2_e, gl2_f, gl2_I, gl2Vec, lieOfPoint_lin, GL2.atMatrix_v]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          gl2_E11, gl2_e, gl2_f, gl2_I, gl2Vec, lieOfPoint_lin, GL2.atMatrix_h₂]
        simp))
    ((GL2.group K).linearJet z)
  rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs] at h
  exact h

private theorem gl2ConeForm_eq_zero {P Q : SL2.P K} (h : gl2ConeForm K P Q = 0) :
    P = 0 ∧ Q = 0 := by
  have h0 : gl2ConeForm K 0 0 = 0 := by simp [gl2ConeForm]
  obtain ⟨_, _, huniq⟩ := gl2_cone_unique_form K 0
  have h1 := huniq (P, Q) h.symm
  have h2 := huniq (0, 0) h0.symm
  exact Prod.ext_iff.mp (h1.trans h2.symm)

private theorem gl2_cone_deriv_generators_of_smooth (s : (GL2.group K).Smooth) (y : Fin 4 → K) :
    ((GL2.group K).coneAction s).deriv (gl2Vec K y) (GL2.res K (GL2.h₁ K)) =
      y 1 • GL2.res K (GL2.v K) + y 2 • GL2.res K (GL2.u K) ∧
    ((GL2.group K).coneAction s).deriv (gl2Vec K y) (GL2.res K (GL2.u K)) =
      (y 0 + y 3) • GL2.res K (GL2.u K) ∧
    ((GL2.group K).coneAction s).deriv (gl2Vec K y) (GL2.res K (GL2.v K)) =
      (y 0 + y 3) • GL2.res K (GL2.v K) := by
  have hch1 : (GL2.group K).contract (gl2Vec K y) (GL2.h₁ K) =
      algebraMap K (GL2.group K).Q (y 0) := by
    rw [GL2.h₁, contract_linearJet, gl2Vec, lieOfPoint_lin, GL2.atMatrix_h₁]
  have hch2 : (GL2.group K).contract (gl2Vec K y) (GL2.h₂ K) =
      algebraMap K (GL2.group K).Q (y 3) := by
    rw [GL2.h₂, contract_linearJet, gl2Vec, lieOfPoint_lin, GL2.atMatrix_h₂]
  have hcu : (GL2.group K).contract (gl2Vec K y) (GL2.u K) =
      algebraMap K (GL2.group K).Q (y 1) := by
    rw [GL2.u, contract_linearJet, gl2Vec, lieOfPoint_lin, GL2.atMatrix_u]
  have hcv : (GL2.group K).contract (gl2Vec K y) (GL2.v K) =
      algebraMap K (GL2.group K).Q (y 2) := by
    rw [GL2.v, contract_linearJet, gl2Vec, lieOfPoint_lin, GL2.atMatrix_v]
  refine ⟨?_, ?_, ?_⟩
  · change ((GL2.group K).coneAction s).deriv (gl2Vec K y)
        ((GL2.group K).polyD.restrict (GL2.h₁ K)) = _
    rw [coneDeriv_restrict, GL2.h₁, (GL2.group K).infinitesimal_linear, ← GL2.h₁,
      GL2.d_h₁, map_add, pow_two, Derivation.leibniz, smul_eq_mul,
      twice K, zero_add, Derivation.leibniz, smul_eq_mul, hcu, hcv]
    change GL2.res K _ = _
    simp only [smul_eq_mul, map_add, map_mul, AlgHom.commutes, Algebra.smul_def]
    ring
  · change ((GL2.group K).coneAction s).deriv (gl2Vec K y)
        ((GL2.group K).polyD.restrict (GL2.u K)) = _
    rw [coneDeriv_restrict, GL2.u, (GL2.group K).infinitesimal_linear, ← GL2.u,
      GL2.d_u, Derivation.leibniz]
    have hw : GL2.res K (GL2.h₁ K) + GL2.res K (GL2.h₂ K) = 0 := by
      rw [← map_add]; exact GL2.res_w K
    change GL2.res K _ = _
    simp only [smul_eq_mul, map_add, map_mul, hch1, hch2, hcu, AlgHom.commutes, Algebra.smul_def]
    calc
      (GL2.res K (GL2.h₁ K) + GL2.res K (GL2.h₂ K)) * algebraMap K (GL2.D K).Cone (y 1) +
          GL2.res K (GL2.u K) *
            (algebraMap K (GL2.D K).Cone (y 0) + algebraMap K (GL2.D K).Cone (y 3))
        = 0 * algebraMap K (GL2.D K).Cone (y 1) +
          GL2.res K (GL2.u K) *
            (algebraMap K (GL2.D K).Cone (y 0) + algebraMap K (GL2.D K).Cone (y 3)) := by rw [hw]
      _ = _ := by ring
  · change ((GL2.group K).coneAction s).deriv (gl2Vec K y)
        ((GL2.group K).polyD.restrict (GL2.v K)) = _
    rw [coneDeriv_restrict, GL2.v, (GL2.group K).infinitesimal_linear, ← GL2.v,
      GL2.d_v, Derivation.leibniz]
    have hw : GL2.res K (GL2.h₁ K) + GL2.res K (GL2.h₂ K) = 0 := by
      rw [← map_add]; exact GL2.res_w K
    change GL2.res K _ = _
    simp only [smul_eq_mul, map_add, map_mul, hch1, hch2, hcv, AlgHom.commutes, Algebra.smul_def]
    calc
      (GL2.res K (GL2.h₁ K) + GL2.res K (GL2.h₂ K)) * algebraMap K (GL2.D K).Cone (y 2) +
          GL2.res K (GL2.v K) *
            (algebraMap K (GL2.D K).Cone (y 0) + algebraMap K (GL2.D K).Cone (y 3))
        = 0 * algebraMap K (GL2.D K).Cone (y 2) +
          GL2.res K (GL2.v K) *
            (algebraMap K (GL2.D K).Cone (y 0) + algebraMap K (GL2.D K).Cone (y 3)) := by rw [hw]
      _ = _ := by ring

theorem gl2_cone_deriv_generators (y : Fin 4 → K) :
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2Vec K y) (GL2.res K (GL2.h₁ K)) =
      y 1 • GL2.res K (GL2.v K) + y 2 • GL2.res K (GL2.u K) ∧
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2Vec K y) (GL2.res K (GL2.u K)) =
      (y 0 + y 3) • GL2.res K (GL2.u K) ∧
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2Vec K y) (GL2.res K (GL2.v K)) =
      (y 0 + y 3) • GL2.res K (GL2.v K) :=
  gl2_cone_deriv_generators_of_smooth K (GL2.reductive K).smooth y

private theorem gl2_cone_derivs_of_smooth (s : (GL2.group K).Smooth) (P Q : SL2.P K) :
    ((GL2.group K).coneAction s).deriv (gl2_e K) (gl2ConeForm K P Q) =
      GL2.res K (GL2.v K) * gl2ConeForm K Q 0 ∧
    ((GL2.group K).coneAction s).deriv (gl2_f K) (gl2ConeForm K P Q) =
      GL2.res K (GL2.u K) * gl2ConeForm K Q 0 ∧
    ((GL2.group K).coneAction s).deriv (gl2_I K) (gl2ConeForm K P Q) = 0 ∧
    ((GL2.group K).coneAction s).deriv (gl2_E11 K) (gl2ConeForm K P Q) =
      gl2ConeForm K (eulerDeriv K P) (eulerDeriv K Q) := by
  have on_uv (y : Fin 4 → K) (r : SL2.P K) :
      ((GL2.group K).coneAction s).deriv (gl2Vec K y)
          (GL2.res K (aeval ![GL2.u K, GL2.v K] r)) =
        (y 0 + y 3) • GL2.res K (aeval ![GL2.u K, GL2.v K] (eulerDeriv K r)) := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, Derivation.map_algebraMap,
        Derivation.map_algebraMap, map_zero, map_zero, smul_zero]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, ha, hb, smul_add]
    | mul_X a i ha =>
      have hX : ((GL2.group K).coneAction s).deriv (gl2Vec K y)
            (GL2.res K (aeval ![GL2.u K, GL2.v K] (X i : SL2.P K))) =
          (y 0 + y 3) • GL2.res K (aeval ![GL2.u K, GL2.v K] (X i : SL2.P K)) := by
        fin_cases i
        · change ((GL2.group K).coneAction s).deriv (gl2Vec K y)
              (GL2.res K (aeval ![GL2.u K, GL2.v K] (X 0 : SL2.P K))) =
            (y 0 + y 3) • GL2.res K (aeval ![GL2.u K, GL2.v K] (X 0 : SL2.P K))
          rw [aeval_X, Matrix.cons_val_zero]
          exact (gl2_cone_deriv_generators_of_smooth K s y).2.1
        · change ((GL2.group K).coneAction s).deriv (gl2Vec K y)
              (GL2.res K (aeval ![GL2.u K, GL2.v K] (X 1 : SL2.P K))) =
            (y 0 + y 3) • GL2.res K (aeval ![GL2.u K, GL2.v K] (X 1 : SL2.P K))
          rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (gl2_cone_deriv_generators_of_smooth K s y).2.2
      rw [map_mul (aeval ![GL2.u K, GL2.v K]), map_mul (GL2.res K), Derivation.leibniz, ha, hX,
        Derivation.leibniz, eulerDeriv_X]
      simp only [smul_eq_mul, map_add, map_mul, Algebra.smul_def]
      ring
  have on_form (y : Fin 4 → K) :
      ((GL2.group K).coneAction s).deriv (gl2Vec K y) (gl2ConeForm K P Q) =
        (y 0 + y 3) • gl2ConeForm K (eulerDeriv K P) (eulerDeriv K Q) +
          (y 1 • GL2.res K (GL2.v K) + y 2 • GL2.res K (GL2.u K)) * gl2ConeForm K Q 0 := by
    rw [gl2ConeForm, map_add, map_mul, map_add, on_uv, Derivation.leibniz, on_uv,
      (gl2_cone_deriv_generators_of_smooth K s y).1, smul_eq_mul]
    simp only [gl2ConeForm, map_add, map_mul, map_zero, mul_zero, add_zero, smul_add,
      mul_smul_comm]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gl2_e, on_form]; simp
  · rw [gl2_f, on_form]; simp
  · rw [gl2_I, on_form]
    have hI0 : (![(1 : K), 0, 0, 1] 0 : K) = 1 := rfl
    have hI1 : (![(1 : K), 0, 0, 1] 1 : K) = 0 := rfl
    have hI2 : (![(1 : K), 0, 0, 1] 2 : K) = 0 := rfl
    have hI3 : (![(1 : K), 0, 0, 1] 3 : K) = 1 := rfl
    rw [hI0, hI1, hI2, hI3, twice K, zero_smul, zero_smul, zero_smul, add_zero, zero_mul, add_zero]
  · rw [gl2_E11, on_form]; simp

/-- On `N_{GL₂}`, `e` acts as `v ∂_h`, `f` acts as `u ∂_h`, `I` acts trivially,
and `E₁₁` acts as the Euler derivation `u ∂_u + v ∂_v`. -/
theorem gl2_cone_derivs (P Q : SL2.P K) :
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2_e K) (gl2ConeForm K P Q) =
      GL2.res K (GL2.v K) * gl2ConeForm K Q 0 ∧
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2_f K) (gl2ConeForm K P Q) =
      GL2.res K (GL2.u K) * gl2ConeForm K Q 0 ∧
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2_I K) (gl2ConeForm K P Q) = 0 ∧
    ((GL2.group K).coneAction (GL2.reductive K).smooth).deriv (gl2_E11 K) (gl2ConeForm K P Q) =
      gl2ConeForm K (eulerDeriv K P) (eulerDeriv K Q) :=
  gl2_cone_derivs_of_smooth K (GL2.reductive K).smooth P Q

private theorem gl2_cone_lieInvariants_iff_of_smooth (s : (GL2.group K).Smooth) (P Q : SL2.P K) :
    gl2ConeForm K P Q ∈ ((GL2.group K).coneAction s).lieInvariants ↔
      Q = 0 ∧ P ∈ PGL2.E K := by
  have hd := gl2_cone_derivs_of_smooth K s P Q
  constructor
  · intro h
    have he := h (gl2_e K)
    rw [hd.1] at he
    have hform : GL2.res K (GL2.v K) * gl2ConeForm K Q 0 = gl2ConeForm K (X 1 * Q) 0 := by
      have hv1 : aeval ![GL2.u K, GL2.v K] (X 1 : SL2.P K) = GL2.v K := by
        rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [gl2ConeForm, map_zero, mul_zero, add_zero, map_mul, hv1]
    rw [hform] at he
    have hXQ : X 1 * Q = 0 := (gl2ConeForm_eq_zero K he).1
    have hQ : Q = 0 := (mul_eq_zero.mp hXQ).resolve_left (X_ne_zero 1)
    subst hQ
    have hE := h (gl2_E11 K)
    rw [hd.2.2.2, map_zero] at hE
    have hEP : eulerDeriv K P = 0 := (gl2ConeForm_eq_zero K hE).1
    exact ⟨rfl, (eulerDeriv_eq_zero_iff K P).mp hEP⟩
  · rintro ⟨rfl, hP⟩ w
    have hEP : eulerDeriv K P = 0 := (eulerDeriv_eq_zero_iff K P).mpr hP
    have h0 : gl2ConeForm K 0 0 = 0 := by simp [gl2ConeForm]
    have hlin := deriv_linear_comb (GL2.group K) ((GL2.group K).coneAction s)
    rw [gl2_lie_decomp K w]
    have h1 :
        ((GL2.group K).coneAction s).deriv
          ((w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • gl2_E11 K +
            w.val.lin (GL2.b K) • gl2_e K +
            w.val.lin (GL2.c K) • gl2_f K +
            w.val.lin (GL2.e K) • gl2_I K) (gl2ConeForm K P 0) =
        (1 : K) • ((GL2.group K).coneAction s).deriv
          ((w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • gl2_E11 K +
            w.val.lin (GL2.b K) • gl2_e K +
            w.val.lin (GL2.c K) • gl2_f K) (gl2ConeForm K P 0) +
        w.val.lin (GL2.e K) • ((GL2.group K).coneAction s).deriv
          (gl2_I K) (gl2ConeForm K P 0) := by
      rw [← hlin, one_smul]
    have h2 :
        ((GL2.group K).coneAction s).deriv
          ((w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • gl2_E11 K +
            w.val.lin (GL2.b K) • gl2_e K +
            w.val.lin (GL2.c K) • gl2_f K) (gl2ConeForm K P 0) =
        (1 : K) • ((GL2.group K).coneAction s).deriv
          ((w.val.lin (GL2.a K) + w.val.lin (GL2.e K)) • gl2_E11 K +
            w.val.lin (GL2.b K) • gl2_e K) (gl2ConeForm K P 0) +
        w.val.lin (GL2.c K) • ((GL2.group K).coneAction s).deriv
          (gl2_f K) (gl2ConeForm K P 0) := by
      rw [← hlin, one_smul]
    change ((GL2.group K).coneAction s).deriv _ (gl2ConeForm K P 0) = 0
    rw [h1, h2, hlin, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hEP, map_zero, h0]
    simp

/-- On `N_{GL₂}`, infinitesimal invariance of `P(u, v) + h Q(u, v)` means
`Q = 0` and `P` is even (`P ∈ K[u², uv, v²]`). -/
theorem gl2_cone_lieInvariants_iff (P Q : SL2.P K) :
    gl2ConeForm K P Q ∈
        ((GL2.group K).coneAction (GL2.reductive K).smooth).lieInvariants ↔
      Q = 0 ∧ P ∈ PGL2.E K :=
  gl2_cone_lieInvariants_iff_of_smooth K (GL2.reductive K).smooth P Q

end GL2Deriv

/-! ### 3. `PGL₂` plane (`w = 0`) and Lie derivations -/

section PGL2Deriv

attribute [local instance] PGL2.finite_type

/-- Explicit Lie algebra elements of `pgl₂`: `pgl2Vec ![l, u, v]`. -/
def pgl2Vec (y : Fin 3 → K) : (PGL2.group K).lie :=
  lieOfPoint (PGL2.group K) (PGL2.atVector K y)

def pgl2_h : (PGL2.group K).lie := pgl2Vec K ![1, 0, 0]
def pgl2_e : (PGL2.group K).lie := pgl2Vec K ![0, 1, 0]
def pgl2_f : (PGL2.group K).lie := pgl2Vec K ![0, 0, 1]

theorem pgl2_lie_decomp (w : (PGL2.group K).lie) :
    w = w.val.lin (PGL2.aa K) • pgl2_h K +
      w.val.lin (PGL2.ab K) • pgl2_e K +
      w.val.lin (PGL2.ac K) • pgl2_f K := by
  apply Subtype.ext
  apply Dual.ext
  intro z
  have hw : DerivesAt (1 : (PGL2.group K).Point K) w.val.lin := fun x y => by
    simpa only [Point.one_eval, Algebra.algebraMap_self_apply] using w.property x y
  let L : PGL2.B K →ₗ[K] K :=
    w.val.lin (PGL2.aa K) • (pgl2_h K).val.lin +
    w.val.lin (PGL2.ab K) • (pgl2_e K).val.lin +
    w.val.lin (PGL2.ac K) • (pgl2_f K).val.lin
  have hs : DerivesAt (1 : (PGL2.group K).Point K) L := fun x y => by
    have h1 := (pgl2_h K).property x y
    have h2 := (pgl2_e K).property x y
    have h3 := (pgl2_f K).property x y
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Point.one_eval, Algebra.algebraMap_self_apply, h1, h2, h3]
    ring
  have h := DFunLike.congr_fun
    (PGL2.jet_ext (K := K) (f := (PGL2.group K).ofVector w.val.lin)
      (g := (PGL2.group K).ofVector L)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          pgl2_h, pgl2_e, pgl2_f, pgl2Vec, lieOfPoint_lin, PGL2.at_l]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          pgl2_h, pgl2_e, pgl2_f, pgl2Vec, lieOfPoint_lin, PGL2.at_u]
        simp)
      (by
        rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs]
        simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          pgl2_h, pgl2_e, pgl2_f, pgl2Vec, lieOfPoint_lin, PGL2.at_v]
        simp))
    ((PGL2.group K).linearJet z)
  rw [← vector_apply, ← vector_apply, vector_ofVector _ hw, vector_ofVector _ hs] at h
  exact h

private theorem pgl2_cone_derivs_of_smooth (s : (PGL2.group K).Smooth) (z : (PGL2.group K).Cone) :
    ((PGL2.group K).coneAction s).deriv (pgl2_e K) z = 0 ∧
    ((PGL2.group K).coneAction s).deriv (pgl2_f K) z = 0 ∧
    PGL2.plane K (((PGL2.group K).coneAction s).deriv (pgl2_h K) z) =
      eulerDeriv K (PGL2.plane K z) := by
  have on_gen (y : Fin 3 → K) :
      ((PGL2.group K).coneAction s).deriv (pgl2Vec K y)
          (PGL2.res K (PGL2.u K)) = y 0 • PGL2.res K (PGL2.u K) ∧
      ((PGL2.group K).coneAction s).deriv (pgl2Vec K y)
          (PGL2.res K (PGL2.v K)) = y 0 • PGL2.res K (PGL2.v K) := by
    constructor
    · change ((PGL2.group K).coneAction s).deriv (pgl2Vec K y)
          ((PGL2.group K).polyD.restrict (PGL2.u K)) = _
      rw [coneDeriv_restrict, PGL2.u, (PGL2.group K).infinitesimal_linear, ← PGL2.u,
        PGL2.d_u, Derivation.leibniz,
        contract_linearJet, contract_linearJet, pgl2Vec, lieOfPoint_lin, lieOfPoint_lin,
        PGL2.at_l, PGL2.at_u]
      change PGL2.res K _ = _
      simp only [smul_eq_mul, map_add, map_mul, PGL2.res_l, zero_mul, zero_add, AlgHom.commutes,
        Algebra.smul_def]
      ring
    · change ((PGL2.group K).coneAction s).deriv (pgl2Vec K y)
          ((PGL2.group K).polyD.restrict (PGL2.v K)) = _
      rw [coneDeriv_restrict, PGL2.v, (PGL2.group K).infinitesimal_linear, ← PGL2.v,
        PGL2.d_v, Derivation.leibniz,
        contract_linearJet, contract_linearJet, pgl2Vec, lieOfPoint_lin, lieOfPoint_lin,
        PGL2.at_l, PGL2.at_v]
      change PGL2.res K _ = _
      simp only [smul_eq_mul, map_add, map_mul, PGL2.res_l, zero_mul, zero_add, AlgHom.commutes,
        Algebra.smul_def]
      ring
  have on_plane (y : Fin 3 → K) (p : SL2.P K) :
      PGL2.plane K (((PGL2.group K).coneAction s).deriv (pgl2Vec K y)
          ((PGL2.plane K).symm p)) =
        y 0 • eulerDeriv K p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [C_eq_algebraMap, AlgEquiv.commutes, Derivation.map_algebraMap,
        Derivation.map_algebraMap, map_zero, smul_zero]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb, smul_add]
    | mul_X a i ha =>
      have hX : PGL2.plane K (((PGL2.group K).coneAction s).deriv
          (pgl2Vec K y) ((PGL2.plane K).symm (X i))) = y 0 • (X i : SL2.P K) := by
        fin_cases i
        · change PGL2.plane K (((PGL2.group K).coneAction s).deriv
              (pgl2Vec K y) (PGL2.fromPlane K (PGL2.U K))) = _
          rw [PGL2.from_U, (on_gen y).1, map_smul]
          exact congrArg (y 0 • ·) (PGL2.plane_u K)
        · change PGL2.plane K (((PGL2.group K).coneAction s).deriv
              (pgl2Vec K y) (PGL2.fromPlane K (PGL2.V K))) = _
          rw [PGL2.from_V, (on_gen y).2, map_smul]
          exact congrArg (y 0 • ·) (PGL2.plane_v K)
      rw [map_mul (PGL2.plane K).symm, Derivation.leibniz, map_add]
      simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply, ha, hX]
      rw [Derivation.leibniz, eulerDeriv_X]
      simp only [smul_eq_mul, smul_add, mul_smul_comm]
  obtain ⟨p, rfl⟩ := (PGL2.plane K).symm.surjective z
  refine ⟨(PGL2.plane K).injective ?_, (PGL2.plane K).injective ?_, ?_⟩
  · rw [pgl2_e, on_plane, map_zero]; simp
  · rw [pgl2_f, on_plane, map_zero]; simp
  · rw [pgl2_h, on_plane, AlgEquiv.apply_symm_apply]; simp

/-- On the plane `k[N_{PGL₂}] ≃ K[u, v]`, both root vectors act trivially and
only the Euler derivation `u ∂_u + v ∂_v` remains. -/
theorem pgl2_cone_derivs (z : (PGL2.group K).Cone) :
    ((PGL2.group K).coneAction (PGL2.reductive K).smooth).deriv (pgl2_e K) z = 0 ∧
    ((PGL2.group K).coneAction (PGL2.reductive K).smooth).deriv (pgl2_f K) z = 0 ∧
    PGL2.plane K (((PGL2.group K).coneAction (PGL2.reductive K).smooth).deriv (pgl2_h K) z) =
      eulerDeriv K (PGL2.plane K z) :=
  pgl2_cone_derivs_of_smooth K (PGL2.reductive K).smooth z

private theorem pgl2_cone_lieInvariants_iff_of_smooth (s : (PGL2.group K).Smooth)
    (z : (PGL2.group K).Cone) :
    z ∈ ((PGL2.group K).coneAction s).lieInvariants ↔ PGL2.plane K z ∈ PGL2.E K := by
  have hd := pgl2_cone_derivs_of_smooth K s z
  constructor
  · intro h
    apply (eulerDeriv_eq_zero_iff K _).mp
    rw [← hd.2.2, h (pgl2_h K), map_zero]
  · intro hz w
    have hEz : ((PGL2.group K).coneAction s).deriv (pgl2_h K) z = 0 := by
      apply (PGL2.plane K).injective
      rw [hd.2.2, map_zero]
      exact (eulerDeriv_eq_zero_iff K _).mpr hz
    have hlin := deriv_linear_comb (PGL2.group K) ((PGL2.group K).coneAction s)
    rw [pgl2_lie_decomp K w]
    have h1 :
        ((PGL2.group K).coneAction s).deriv
          (w.val.lin (PGL2.aa K) • pgl2_h K + w.val.lin (PGL2.ab K) • pgl2_e K +
            w.val.lin (PGL2.ac K) • pgl2_f K) z =
        (1 : K) • ((PGL2.group K).coneAction s).deriv
          (w.val.lin (PGL2.aa K) • pgl2_h K + w.val.lin (PGL2.ab K) • pgl2_e K) z +
        w.val.lin (PGL2.ac K) • ((PGL2.group K).coneAction s).deriv
          (pgl2_f K) z := by
      rw [← hlin, one_smul]
    change ((PGL2.group K).coneAction s).deriv _ z = 0
    rw [h1, hlin, hEz, hd.1, hd.2.1]
    simp

/-- On `N_{PGL₂} ≃ K[u, v]`, infinitesimal invariance is precisely vanishing under
the Euler derivation, i.e., `P ∈ K[u², uv, v²]`. -/
theorem pgl2_cone_lieInvariants_iff (z : (PGL2.group K).Cone) :
    z ∈ ((PGL2.group K).coneAction (PGL2.reductive K).smooth).lieInvariants ↔
      PGL2.plane K z ∈ PGL2.E K :=
  pgl2_cone_lieInvariants_iff_of_smooth K (PGL2.reductive K).smooth z

end PGL2Deriv

/-! ### 4. Tate pullbacks of `GL₂` and `PGL₂` into `T_{SL₂} = K[b, c]` and symbols `u², uv, v²` -/

section TatePullbacks

attribute [local instance] GL2.finite_type PGL2.finite_type

/-- The untwisted generators `b, c` of `T_{SL₂}` have nontrivial `μ₂`-character
(acting by `1 + ε ≠ 1` over `Trunc (SL2.Coord K) 2`), whereas `b², bc, c²` are
`μ₂`-invariant. -/
theorem sl2_generators_mu2_character :
    PGL2.odd K (SL2.b K) = SL2.b K ∧ PGL2.odd K (SL2.c K) = SL2.c K ∧
    SL2.b K ∉ PGL2.even K ∧ SL2.c K ∉ PGL2.even K ∧
    SL2.b K ^ 2 ∈ PGL2.even K ∧ SL2.b K * SL2.c K ∈ PGL2.even K ∧
    SL2.c K ^ 2 ∈ PGL2.even K := by
  have hb : PGL2.odd K (SL2.b K) = SL2.b K := PGL2.odd_x K (0, 1)
  have hc : PGL2.odd K (SL2.c K) = SL2.c K := PGL2.odd_x K (1, 0)
  have hbnz : SL2.b K ≠ 0 := by
    intro h
    have h0 := congrArg (SL2.evaluate K (SL2.matrix (1 : K) 1 0 1 (by simp))) h
    rw [SL2.b, SL2.eval_entry, map_zero] at h0
    exact one_ne_zero h0
  have hcnz : SL2.c K ≠ 0 := by
    intro h
    have h0 := congrArg (SL2.evaluate K (SL2.matrix (1 : K) 0 1 1 (by simp))) h
    rw [SL2.c, SL2.eval_entry, map_zero] at h0
    exact one_ne_zero h0
  refine ⟨hb, hc, ?_, ?_, PGL2.square_even K (SL2.b K), ?_, PGL2.square_even K (SL2.c K)⟩
  · intro h; exact hbnz (hb.symm.trans ((PGL2.mem_even K _).mp h))
  · intro h; exact hcnz (hc.symm.trans ((PGL2.mem_even K _).mp h))
  · exact PGL2.q_mem K (0, 1) (1, 0)

private theorem sl2_symbol_deg2 (p : SL2.P K) (hp : p.IsHomogeneous 2)
    (hmem : SL2.tate K p ∈ (SL2.group K).F 2) :
    (SL2.reductive K).maps.symbol (Symbol.term (SL2.group K).F 2 (SL2.tate K p) hmem) =
      SL2.cohomology K p := by
  have hread := SL2.read_term K hmem
  rw [AlgEquiv.symm_apply_apply, Local.hom_component_self hp] at hread
  have hlead : SL2.graded K p = Symbol.term (SL2.group K).F 2 (SL2.tate K p) hmem :=
    SL2.read_injective K ((SL2.read_graded K p).trans hread.symm)
  rw [← hlead]
  rfl

private theorem sl2_symbol_u2 (h0 : SL2.tate K (X 0 ^ 2) ∈ (SL2.group K).F 2) :
    (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
      (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 0 ^ 2)) h0)) =
    (SL2.group K).polyD.cls (SL2.z K 0 ^ 2) := by
  have hhom0 : (X 0 ^ 2 : SL2.P K).IsHomogeneous 2 := (isHomogeneous_X K 0).pow 2
  rw [sl2_symbol_deg2 K _ hhom0 h0, map_pow, map_pow, SL2.representative K 0, map_pow]

private theorem sl2_symbol_uv (h1 : SL2.tate K (X 0 * X 1) ∈ (SL2.group K).F 2) :
    (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
      (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 0 * X 1)) h1)) =
    (SL2.group K).polyD.cls (SL2.z K 0 * SL2.z K 1) := by
  have hhom1 : (X 0 * X 1 : SL2.P K).IsHomogeneous 2 := by
    simpa only [show (1 : ℕ) + 1 = 2 from rfl] using
      (isHomogeneous_X K 0).mul (isHomogeneous_X K 1)
  rw [sl2_symbol_deg2 K _ hhom1 h1, map_mul, map_mul,
    SL2.representative K 0, SL2.representative K 1, map_mul]

private theorem sl2_symbol_v2 (h2 : SL2.tate K (X 1 ^ 2) ∈ (SL2.group K).F 2) :
    (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
      (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 1 ^ 2)) h2)) =
    (SL2.group K).polyD.cls (SL2.z K 1 ^ 2) := by
  have hhom2 : (X 1 ^ 2 : SL2.P K).IsHomogeneous 2 := (isHomogeneous_X K 1).pow 2
  rw [sl2_symbol_deg2 K _ hhom2 h2, map_pow, map_pow, SL2.representative K 1, map_pow]

/-- Both `T_{GL₂}` and `T_{PGL₂}` pull back into `T_{SL₂} = K[b, c]` with exact
image `K[b², bc, c²]`, and the three generators have symbols `u², uv, v²`. -/
theorem tate_pullbacks_and_symbols :
    (GL2.toSL K).pullT.range =
      Algebra.adjoin K {SL2.tate K (X 0 ^ 2), SL2.tate K (X 0 * X 1), SL2.tate K (X 1 ^ 2)} ∧
    (PGL2.projection K).pullT.range =
      Algebra.adjoin K {SL2.tate K (X 0 ^ 2), SL2.tate K (X 0 * X 1), SL2.tate K (X 1 ^ 2)} ∧
    (SL2.tate K (X 0 ^ 2) ∈ (SL2.group K).F 2 ∧ SL2.tate K (X 0 ^ 2) ∉ (SL2.group K).F 3) ∧
    (SL2.tate K (X 0 * X 1) ∈ (SL2.group K).F 2 ∧ SL2.tate K (X 0 * X 1) ∉ (SL2.group K).F 3) ∧
    (SL2.tate K (X 1 ^ 2) ∈ (SL2.group K).F 2 ∧ SL2.tate K (X 1 ^ 2) ∉ (SL2.group K).F 3) ∧
    (∀ (h0 : SL2.tate K (X 0 ^ 2) ∈ (SL2.group K).F 2),
      (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
        (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 0 ^ 2)) h0)) =
      (SL2.group K).polyD.cls (SL2.z K 0 ^ 2)) ∧
    (∀ (h1 : SL2.tate K (X 0 * X 1) ∈ (SL2.group K).F 2),
      (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
        (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 0 * X 1)) h1)) =
      (SL2.group K).polyD.cls (SL2.z K 0 * SL2.z K 1)) ∧
    (∀ (h2 : SL2.tate K (X 1 ^ 2) ∈ (SL2.group K).F 2),
      (SL2.group K).extComparison ((SL2.reductive K).maps.symbol
        (Symbol.term (SL2.group K).F 2 (SL2.tate K (X 1 ^ 2)) h2)) =
      (SL2.group K).polyD.cls (SL2.z K 1 ^ 2)) := by
  have hrangePGL : (PGL2.projection K).pullT.range =
      Algebra.adjoin K {SL2.tate K (X 0 ^ 2), SL2.tate K (X 0 * X 1), SL2.tate K (X 1 ^ 2)} := by
    have hmap : (PGL2.E K).map (SL2.tate K).toAlgHom =
        Algebra.adjoin K {SL2.tate K (X 0 ^ 2), SL2.tate K (X 0 * X 1), SL2.tate K (X 1 ^ 2)} := by
      rw [PGL2.E, AlgHom.map_adjoin]
      simp [Set.image_insert_eq, PGL2.U, PGL2.V]
    rw [← hmap]
    apply Subalgebra.ext
    intro y
    obtain ⟨p, rfl⟩ := (SL2.tate K).surjective y
    rw [PGL2.pullT_range]
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      rwa [(SL2.tate K).injective hqp] at hq
  have hrangeGL : (GL2.toSL K).pullT.range = (PGL2.projection K).pullT.range := by
    apply Subalgebra.ext
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(GL2.pullTEquiv K).symm z, ?_⟩
      change (PGL2.projection K).pullT ((GL2.pullTEquiv K).symm z) = (GL2.toSL K).pullT z
      rw [← GL2.toSL_pullT_comp_toPGL, ← GL2.pullTEquiv_apply, AlgEquiv.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      exact ⟨(GL2.toPGL K).pullT z, GL2.toSL_pullT_comp_toPGL K z⟩
  have hhom0 : (X 0 ^ 2 : SL2.P K).IsHomogeneous 2 := (isHomogeneous_X K 0).pow 2
  have hhom1 : (X 0 * X 1 : SL2.P K).IsHomogeneous 2 := by
    simpa only [show (1 : ℕ) + 1 = 2 from rfl] using
      (isHomogeneous_X K 0).mul (isHomogeneous_X K 1)
  have hhom2 : (X 1 ^ 2 : SL2.P K).IsHomogeneous 2 := (isHomogeneous_X K 1).pow 2
  exact ⟨hrangeGL.trans hrangePGL, hrangePGL,
    SL2.tate_exact K hhom0 (pow_ne_zero _ (X_ne_zero _)),
    SL2.tate_exact K hhom1 (mul_ne_zero (X_ne_zero _) (X_ne_zero _)),
    SL2.tate_exact K hhom2 (pow_ne_zero _ (X_ne_zero _)),
    sl2_symbol_u2 K, sl2_symbol_uv K, sl2_symbol_v2 K⟩

end TatePullbacks

end
end CharTwo.Highest
