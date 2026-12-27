import CharTwo.TorusFlags
import CharTwo.SymbolSchemeLaurent
import CharTwo.GroupFunctorReductive
import CharTwo.OrderQuotient
import CharTwo.DirectA
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Split tori: explicit `G_m^n` model and cohomology reduction

Formalizes the split-torus base case of `central.tex` (lines 13–21):
1. Constructs the explicit rank-`n` split torus `splitTorus K n` on the Laurent
   algebra `SplitMap.Laurent K n` via `GroupFunctor.Coordinates`, and proves it is
   of finite type, smooth, a split torus (`IsSplitTorus`), and connected reductive
   in characteristic two.
2. For any smooth finite-type split torus `Z` over an algebraically closed field `K`
   of characteristic two (and in particular for `splitTorus K n`), proves
   - `Z.H ≃ₐ[K] K`,
   - `Z.FirstExt ≃ₐ[K] K`,
   - `Z.T ≃ₐ[K] K`, and
   - `∀ q : ℤ, 0 < q → Z.orderAt q = ⊥` (as well as `Z.F n = ⊥` for `n ≠ 0`).
3. Proves the 2-power-order-free property of any smooth split torus over every field
   extension, used by `CentralProduct.lean`.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice CharTwo.Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K]

private theorem pow_two_pow_eq_one {L : Type} [Field L] [CharP L 2] {x : L} {k : ℕ}
    (h : x ^ (2 ^ k) = 1) : x = 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact h
    have h0 : (x ^ (2 ^ k) + 1) ^ 2 = 0 := by
      rw [add_sq L, hsq, one_pow, CharTwo.add_self_eq_zero]
    have h1 : x ^ (2 ^ k) + 1 = 0 := sq_eq_zero_iff.mp h0
    calc
      x ^ (2 ^ k) = x ^ (2 ^ k) + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (x ^ (2 ^ k) + 1) + 1 := by rw [add_assoc]
      _ = 1 := by rw [h1, zero_add]

section ExplicitSplitTorus

/-- The functor of points `R ↦ (Fin n → Rˣ)` of the rank-`n` split torus `G_m^n`. -/
def torusFunctor (K : Type) [Field K] (n : ℕ) : GroupFunctor K where
  obj R _ _ := Fin n → Rˣ
  group _ _ _ := inferInstance
  map {_ _ _ _ _ _} u :=
    { toFun := fun t i => Units.map u.toRingHom.toMonoidHom (t i)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  id _ _ _ _ := funext fun _ => Units.ext rfl
  comp _ _ _ := funext fun _ => Units.ext rfl

/-- Coordinate representation of `G_m^n` by the Laurent algebra `SplitMap.Laurent K n`. -/
def torusCoordinates (K : Type) [Field K] (n : ℕ) :
    (torusFunctor K n).Coordinates (SplitMap.Laurent K n) where
  chart _ _ _ :=
    { toFun := SplitMap.tuple
      invFun := SplitMap.eval K
      left_inv := SplitMap.eval_tuple
      right_inv := SplitMap.tuple_eval }
  natural _ _ := funext fun _ => Units.ext rfl

/-- The explicit rank-`n` split multiplicative torus `G_m^n` over `K`. -/
def splitTorus (K : Type) [Field K] (n : ℕ) : AffineGroup K (SplitMap.Laurent K n) :=
  (torusCoordinates K n).groupScheme

/-- `SplitMap.Laurent K n` is a finitely generated `K`-algebra. -/
theorem splitTorus_finiteType (K : Type) [Field K] (n : ℕ) :
    Algebra.FiniteType K (SplitMap.Laurent K n) := by
  classical
  let s : Finset (SplitMap.Laurent K n) :=
    Finset.univ.image (fun i : Fin n => AddMonoidAlgebra.single (Torus.chartIndex i) (1 : K)) ∪
    Finset.univ.image (fun i : Fin n => AddMonoidAlgebra.single (-Torus.chartIndex i) (1 : K))
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  have hsingle_pow (v : Lattice n) (k : ℕ) :
      AddMonoidAlgebra.single ((k : ℤ) • v) (1 : K) =
        (AddMonoidAlgebra.single v (1 : K)) ^ k := by
    induction k with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ k ih =>
      rw [pow_succ, ← ih, AddMonoidAlgebra.single_mul_single, one_mul,
        Nat.cast_succ, add_smul, one_smul]
  have hmem (f : SplitMap.Laurent K n) : f ∈ Algebra.adjoin K (s : Set _) := by
    induction f using AddMonoidAlgebra.induction_on with
    | of a =>
      have hpow (i : Fin n) (m : ℤ) :
          AddMonoidAlgebra.single (m • Torus.chartIndex i) (1 : K) ∈ Algebra.adjoin K (s : Set _) := by
        rcases le_total 0 m with hm | hm
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
          have h1 : AddMonoidAlgebra.single (Torus.chartIndex i) (1 : K) ∈ Algebra.adjoin K (s : Set _) :=
            Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          rw [hsingle_pow]
          exact Subalgebra.pow_mem _ h1 k
        · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
          have hm' : m = -(k : ℤ) := by omega
          rw [hm', neg_smul, ← smul_neg, hsingle_pow]
          have h1 : AddMonoidAlgebra.single (-Torus.chartIndex i) (1 : K) ∈ Algebra.adjoin K (s : Set _) :=
            Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          exact Subalgebra.pow_mem _ h1 k
      have hprod : AddMonoidAlgebra.of K (Lattice n) (Multiplicative.ofAdd a) =
          ∏ i : Fin n, AddMonoidAlgebra.single (a i • Torus.chartIndex i) (1 : K) := by
        rw [AddMonoidAlgebra.of_apply]
        conv_lhs => rw [← Torus.chartIndex_sum a]
        have aux : ∀ (t : Finset (Fin n)),
            AddMonoidAlgebra.single (∑ i ∈ t, a i • Torus.chartIndex i) (1 : K) =
              ∏ i ∈ t, AddMonoidAlgebra.single (a i • Torus.chartIndex i) (1 : K) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp [AddMonoidAlgebra.one_def]
          | @insert i t hi ih =>
            rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih,
              AddMonoidAlgebra.single_mul_single, one_mul]
        exact aux Finset.univ
      rw [hprod]
      exact Subalgebra.prod_mem _ fun i _ => hpow i (a i)
    | add x y hx hy => exact Subalgebra.add_mem _ hx hy
    | smul c x hx => exact Subalgebra.smul_mem _ hx c
  exact hmem f

/-- `splitTorus K n` is smooth over any field `K`. -/
theorem splitTorus_smooth (K : Type) [Field K] (n : ℕ) : (splitTorus K n).Smooth := by
  apply (torusCoordinates K n).smooth_iff.mp
  intro R S _ _ _ _ p hp hsq t
  have lift_unit (i : Fin n) : ∃ u : Rˣ, Units.map p.toRingHom.toMonoidHom u = t i := by
    obtain ⟨a, ha⟩ := hp (t i : S)
    obtain ⟨b, hb⟩ := hp (((t i)⁻¹ : Sˣ) : S)
    let d : R := 1 - a * b
    have hd : p d = 0 := by
      simp only [d, map_sub, map_one, map_mul, ha, hb]
      change 1 - ((t i : S) * (((t i)⁻¹ : Sˣ) : S)) = 0
      rw [Units.mul_inv, sub_self]
    have hd2 : d * d = 0 := hsq d d hd hd
    have hab : a * (b * (1 + d)) = 1 := by
      calc
        a * (b * (1 + d)) = (a * b) * (1 + d) := by ring
        _ = (1 - d) * (1 + d) := by simp only [d]; ring
        _ = 1 - d * d := by ring
        _ = 1 := by rw [hd2, sub_zero]
    refine ⟨Units.mkOfMulEqOne a (b * (1 + d)) hab, Units.ext ?_⟩
    exact ha
  choose u hu using lift_unit
  exact ⟨u, funext hu⟩

/-- The canonical torus chart on `splitTorus K n`, surjective on `K`-points. -/
def splitTorus_chart (K : Type) [Field K] (n : ℕ) : (splitTorus K n).Torus n where
  τ := ((torusCoordinates K n).points K).symm.toMonoidHom
  closed := fun _ hx => (hx ⟨((torusCoordinates K n).points K) _, MulEquiv.symm_apply_apply _ _⟩).elim
  regular a := by
    refine ⟨a.coeff.support, fun i => a.coeff i, fun t => ?_⟩
    change SplitMap.eval K t a = ∑ i ∈ a.coeff.support, a.coeff i * (character i t : K)
    rw [SplitMap.eval, AddMonoidAlgebra.lift_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a.coeff i • ((character i t : K)) = a.coeff i * (character i t : K)
    rw [smul_eq_mul]
  coordinates i := ⟨AddMonoidAlgebra.single (Torus.chartIndex i) 1, fun t => by
    change SplitMap.eval K t (AddMonoidAlgebra.single (Torus.chartIndex i) 1) = (t i : K)
    rw [SplitMap.eval_single, Torus.chartIndex_eval, one_smul]⟩

theorem splitTorus_chart_surjective (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (splitTorus_chart K n).τ :=
  ((torusCoordinates K n).points K).symm.surjective

theorem splitTorus_isSplitTorus (K : Type) [Field K] (n : ℕ) :
    (splitTorus K n).IsSplitTorus :=
  ⟨n, splitTorus_chart K n, splitTorus_chart_surjective K n⟩

/-- Every Laurent polynomial ring `SplitMap.Laurent L n` over a field `L` is an integral domain. -/
private theorem laurent_mul_ne_zero {L : Type} [Field L] {n : ℕ}
    {P Q : SplitMap.Laurent L n} (hP : P ≠ 0) (hQ : Q ≠ 0) : P * Q ≠ 0 := by
  classical
  let S := P.coeff.support ∪ Q.coeff.support
  let N : ℕ := S.sup (fun a => Finset.univ.sup (fun i : Fin n => (a i).natAbs))
  have hN (a : Lattice n) (ha : a ∈ S) (i : Fin n) : 0 ≤ a i + (N : ℤ) := by
    have h1 : (a i).natAbs ≤ Finset.univ.sup (fun j : Fin n => (a j).natAbs) :=
      Finset.le_sup (f := fun j : Fin n => (a j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin n => (a j).natAbs) ≤ N :=
      Finset.le_sup (f := fun b => Finset.univ.sup (fun j : Fin n => (b j).natAbs)) ha
    have hle : (a i).natAbs ≤ N := le_trans h1 h2
    have habs := neg_abs_le (a i)
    have : |(a i)| = ((a i).natAbs : ℤ) := Int.abs_eq_natAbs (a i)
    omega
  let φ (a : Lattice n) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i + (N : ℤ)).toNat)
  have hφ_apply (a : Lattice n) (i : Fin n) : φ a i = (a i + (N : ℤ)).toNat := rfl
  have hφ_inj {a b : Lattice n} (ha : a ∈ S) (hb : b ∈ S) (h : φ a = φ b) : a = b := by
    funext i
    have hi : (a i + (N : ℤ)).toNat = (b i + (N : ℤ)).toNat := congrArg (fun f => f i) h
    have ha' := hN a ha i
    have hb' := hN b hb i
    omega
  let shift (R : SplitMap.Laurent L n) : MvPolynomial (Fin n) L :=
    ∑ a ∈ R.coeff.support, MvPolynomial.monomial (φ a) (R.coeff a)
  have hshift_ne (R : SplitMap.Laurent L n) (hR : R.coeff.support ⊆ S) (hR0 : R ≠ 0) :
      shift R ≠ 0 := by
    intro h0
    apply hR0
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    change R.coeff a = 0
    by_cases ha : a ∈ R.coeff.support
    · have hc := congrArg (fun p : MvPolynomial (Fin n) L => p.coeff (φ a)) h0
      simp only [shift, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      rw [Finset.sum_eq_single a] at hc
      · simpa using hc
      · intro b hb hba
        rw [ite_eq_right (fun heq => hba (hφ_inj (hR hb) (hR ha) heq))]
      · intro hna
        exact (hna ha).elim
    · exact Finsupp.notMem_support_iff.mp ha
  intro hPQ
  have hprod0 : shift P * shift Q = 0 := by
    apply MvPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [shift, Finset.mul_sum, Finset.sum_mul, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    let m : Lattice n := fun i => (d i : ℤ) - (2 * (N : ℤ))
    have hcoeff_m : (P * Q).coeff m = 0 := by
      rw [hPQ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hmul_eq : (P * Q).coeff m =
        ∑ a ∈ P.coeff.support, ∑ b ∈ Q.coeff.support,
          if a + b = m then P.coeff a * Q.coeff b else 0 := by
      rw [AddMonoidAlgebra.mul_def]
      simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      change Finsupp.applyAddHom m _ = _
      simp only [map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    conv_rhs => rw [← hcoeff_m, hmul_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hiff : φ a + φ b = d ↔ a + b = m := by
      constructor
      · intro h
        funext i
        have hi : (a i + (N : ℤ)).toNat + (b i + (N : ℤ)).toNat = d i := by
          have := congrArg (fun f : Fin n →₀ ℕ => f i) h
          simpa [hφ_apply] using this
        have ha' := hN a (Finset.mem_union_left _ ha) i
        have hb' := hN b (Finset.mem_union_right _ hb) i
        change a i + b i = (d i : ℤ) - (2 * (N : ℤ))
        omega
      · intro h
        apply Finsupp.ext
        intro i
        have hi : a i + b i = (d i : ℤ) - (2 * (N : ℤ)) := congrFun h i
        have ha' := hN a (Finset.mem_union_left _ ha) i
        have hb' := hN b (Finset.mem_union_right _ hb) i
        change (a i + (N : ℤ)).toNat + (b i + (N : ℤ)).toNat = d i
        omega
    simp only [hiff]
  rcases mul_eq_zero.mp hprod0 with h1 | h2
  · exact hshift_ne P Finset.subset_union_left hP h1
  · exact hshift_ne Q Finset.subset_union_right hQ h2

/-- Over any infinite field `L`, a nonzero Laurent polynomial cannot have zero product with
another nonzero Laurent polynomial on `Fin n → Lˣ`. -/
private theorem laurent_eval_mul_ne_zero {L : Type} [Field L] [Infinite L] {n : ℕ}
    {P Q : SplitMap.Laurent L n} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ t : Fin n → Lˣ, SplitMap.eval L t P * SplitMap.eval L t Q ≠ 0 := by
  by_contra! hall
  apply laurent_mul_ne_zero hP hQ
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  change (P * Q).coeff a = 0
  have hcoeff := Lattice.coefficient_eq (K := L) (P * Q).coeff.support (fun i => (P * Q).coeff i)
    (fun _ => 0) (fun t => by
      have ht : SplitMap.eval L t (P * Q) = 0 := by rw [map_mul, hall t]
      rw [SplitMap.eval, AddMonoidAlgebra.lift_apply, Finsupp.sum] at ht
      change ∑ i ∈ (P * Q).coeff.support, (P * Q).coeff i * (i.character t : L) = 0 at ht
      simpa only [smul_eq_mul, mul_comm, zero_mul, Finset.sum_const_zero] using ht)
  by_cases ha : a ∈ (P * Q).coeff.support
  · exact hcoeff a ha
  · exact Finsupp.notMem_support_iff.mp ha

/-- `splitTorus K n` is connected reductive over any field `K` of characteristic two. -/
theorem splitTorus_reductive (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (splitTorus K n).Reductive := by
  apply (torusCoordinates K n).reductive_iff.mp
  refine ⟨(torusCoordinates K n).smooth_iff.mpr (splitTorus_smooth K n), ?_, ?_⟩
  · -- Geometric connectedness over every algebraically closed extension `L`.
    intro L _ _ _
    refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV hcov hdisj => ?_⟩
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨x, _, hxU⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, _, hyV⟩ := Set.not_subset.mp hnot.2
    obtain ⟨f, hf_reg, hfx, hfU⟩ := hU x hxU
    obtain ⟨g, hg_reg, hgy, hgV⟩ := hV y hyV
    let liftK : SplitMap.Laurent K n →ₐ[K] SplitMap.Laurent L n :=
      AddMonoidAlgebra.lift K (SplitMap.Laurent L n) (Lattice n)
        (AddMonoidAlgebra.of L (Lattice n))
    have hlift (q : SplitMap.Laurent K n) (t : Fin n → Lˣ) :
        SplitMap.eval L t (liftK q) = SplitMap.eval K t q := by
      induction q using AddMonoidAlgebra.induction_on with
      | of b =>
        change SplitMap.eval L t
            (AddMonoidAlgebra.lift K (SplitMap.Laurent L n) (Lattice n)
              (AddMonoidAlgebra.of L (Lattice n))
              (AddMonoidAlgebra.of K (Lattice n) (Multiplicative.ofAdd b))) =
          SplitMap.eval K t (AddMonoidAlgebra.of K (Lattice n) (Multiplicative.ofAdd b))
        rw [AddMonoidAlgebra.lift_of, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply,
          SplitMap.eval_single, SplitMap.eval_single, one_smul, one_smul]
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | smul k u hu =>
        rw [map_smul liftK, map_smul (SplitMap.eval K t), ← hu, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply K L (SplitMap.Laurent L n), AlgHom.commutes,
          ← Algebra.smul_def, algebraMap_smul]
    have to_laurent (h : (Fin n → Lˣ) → L) (hreg : (torusFunctor K n).Regular h) :
        ∃ P : SplitMap.Laurent L n, ∀ t : Fin n → Lˣ, h t = SplitMap.eval L t P := by
      obtain ⟨m, a, c, heq⟩ := hreg
      refine ⟨∑ j : Fin m, c j • liftK ((torusCoordinates K n).value (a j)), fun t => ?_⟩
      rw [heq t, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hlift, smul_eq_mul]
      have hval := (torusCoordinates K n).value_apply (a j) (((torusCoordinates K n).points L).symm t)
      rw [MulEquiv.apply_symm_apply ((torusCoordinates K n).points L) t] at hval
      rw [hval]
      rfl
    obtain ⟨P, hP⟩ := to_laurent f hf_reg
    obtain ⟨Q, hQ⟩ := to_laurent g hg_reg
    have hP0 : P ≠ 0 := fun h0 => hfx (by rw [hP x, h0, map_zero])
    have hQ0 : Q ≠ 0 := fun h0 => hgy (by rw [hQ y, h0, map_zero])
    obtain ⟨t, ht⟩ := laurent_eval_mul_ne_zero hP0 hQ0
    rcases hcov (Set.mem_univ t) with htU | htV
    · exact ht (by rw [← hP t, ← hQ t, hfU t htU, zero_mul])
    · exact ht (by rw [← hP t, ← hQ t, hgV t htV, mul_zero])
  · -- Trivial unipotent radical over every algebraically closed extension `L`.
    intro L _ _ _ U _ _ _ hunip
    have : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨k, hk⟩ := hunip u hu
    rw [Subgroup.mem_bot]
    funext i
    apply Units.ext
    have hi : ((u i : L)) ^ (2 ^ k) = 1 := by
      have hu' : (u i) ^ (2 ^ k) = 1 := congrFun hk i
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu'
    exact pow_two_pow_eq_one hi

end ExplicitSplitTorus

section GeneralSplitTorus
variable [CommRing A] [Algebra K A]

/-- For a smooth split torus over an algebraically closed field of characteristic two,
no `L`-point of any field extension `L / K` has nontrivial `2`-power order. -/
theorem IsSplitTorus.unipotent_point_eq_one [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : AffineGroup K A} (s : Z.Smooth) (hT : Z.IsSplitTorus)
    {L : Type} [Field L] [Algebra K L] {z : Z.Point L} {k : ℕ} (hk : z ^ (2 ^ k) = 1) :
    z = 1 := by
  have : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  obtain ⟨r, T, full⟩ := hT
  have sep : Z.separating := Z.separating_of_smooth s
  have hΔ (α : Lattice r) : Z.Δ (T.monomial α) = T.monomial α ⊗ₜ[K] T.monomial α := by
    apply sep.specialize_ext
    intro h
    apply sep
    intro g
    have hL : g.eval (specialize A h (Z.Δ (T.monomial α))) = (g * h).eval (T.monomial α) := by
      rw [Point.mul_eval]
      generalize Z.Δ (T.monomial α) = t
      induction t using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b =>
        rw [specialize_simple, Algebra.TensorProduct.productMap_apply_tmul, map_smul,
          smul_eq_mul, mul_comm]
    rw [hL, specialize_simple, map_smul, smul_eq_mul]
    obtain ⟨t, rfl⟩ := full g
    obtain ⟨u, rfl⟩ := full h
    rw [← map_mul, T.eval_monomial, T.eval_monomial, T.eval_monomial, character_mul,
      Units.val_mul, mul_comm]
  have hmul (α : Lattice r) (u v : Z.Point L) :
      (u * v).eval (T.monomial α) = u.eval (T.monomial α) * v.eval (T.monomial α) := by
    rw [Point.mul_eval, hΔ α, Algebra.TensorProduct.productMap_apply_tmul]
  have hpow (α : Lattice r) (m : ℕ) : (z ^ m).eval (T.monomial α) = (z.eval (T.monomial α)) ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, Point.one_eval, T.counit_monomial, map_one]
    | succ m ih => rw [pow_succ, pow_succ, hmul, ih]
  have heval (α : Lattice r) : z.eval (T.monomial α) = 1 := by
    have h1 : (z.eval (T.monomial α)) ^ (2 ^ k) = 1 := by
      rw [← hpow, hk, Point.one_eval, T.counit_monomial, map_one]
    exact pow_two_pow_eq_one h1
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨S, c, rfl⟩ := T.monomials_span full sep a
  simp only [map_sum, map_smul, heval, Point.one_eval, T.counit_monomial, map_one]

/-- Any smooth split torus over an algebraically closed field of characteristic two has
`Z.H ≃ₐ[K] K`. -/
def IsSplitTorus.H_equiv_field [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : AffineGroup K A} (s : Z.Smooth) (hT : Z.IsSplitTorus) : Z.H ≃ₐ[K] K := by
  let : Nontrivial Z.H := Bar.nontrivial_cup K Z.Aug
  have hsurj : Function.Surjective (algebraMap K Z.H) := by
    obtain ⟨r, T, full⟩ := hT
    exact T.cup_scalar full (Z.separating_of_smooth s)
  exact (AlgEquiv.ofBijective (Algebra.ofId K Z.H) ⟨(algebraMap K Z.H).injective, hsurj⟩).symm

/-- Any smooth split torus over an algebraically closed field of characteristic two has
`Z.FirstExt ≃ₐ[K] K`. -/
def IsSplitTorus.FirstExt_equiv_field [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : AffineGroup K A} (s : Z.Smooth) (hT : Z.IsSplitTorus) : Z.FirstExt ≃ₐ[K] K :=
  Z.barExt.symm.trans (hT.H_equiv_field s)

/-- Any smooth split torus over an algebraically closed field of characteristic two has
`Z.T ≃ₐ[K] K`. -/
def IsSplitTorus.T_equiv_field [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : AffineGroup K A} (s : Z.Smooth) (hT : Z.IsSplitTorus) : Z.T ≃ₐ[K] K := by
  let : Nontrivial Z.T := Z.tateCounit.toRingHom.domain_nontrivial
  have hsurj : Function.Surjective (algebraMap K Z.T) := by
    obtain ⟨r, T, full⟩ := hT
    exact T.tate_scalar full (Z.separating_of_smooth s)
  exact (AlgEquiv.ofBijective (Algebra.ofId K Z.T) ⟨(algebraMap K Z.T).injective, hsurj⟩).symm

/-- For any smooth split torus over an algebraically closed field of characteristic two,
all positive filtration steps `Z.orderAt q` (`q > 0`) vanish. -/
theorem IsSplitTorus.orderAt_pos_eq_bot [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {Z : AffineGroup K A} (s : Z.Smooth) (hT : Z.IsSplitTorus) {q : ℤ} (hq : 0 < q) :
    Z.orderAt q = ⊥ := by
  obtain ⟨r, T, full⟩ := hT
  exact T.positive_filtration full (Z.separating_of_smooth s) (by omega)

/-- Instantiation on the explicit rank-`n` split torus `G_m^n`. -/
def splitTorus_H_equiv [CharP K 2] [IsAlgClosed K] (n : ℕ) :
    letI := splitTorus_finiteType K n
    (splitTorus K n).H ≃ₐ[K] K := by
  let := splitTorus_finiteType K n
  exact (splitTorus_isSplitTorus K n).H_equiv_field (splitTorus_smooth K n)

def splitTorus_FirstExt_equiv [CharP K 2] [IsAlgClosed K] (n : ℕ) :
    letI := splitTorus_finiteType K n
    (splitTorus K n).FirstExt ≃ₐ[K] K := by
  let := splitTorus_finiteType K n
  exact (splitTorus_isSplitTorus K n).FirstExt_equiv_field (splitTorus_smooth K n)

def splitTorus_T_equiv [CharP K 2] [IsAlgClosed K] (n : ℕ) :
    letI := splitTorus_finiteType K n
    (splitTorus K n).T ≃ₐ[K] K := by
  let := splitTorus_finiteType K n
  exact (splitTorus_isSplitTorus K n).T_equiv_field (splitTorus_smooth K n)

theorem splitTorus_orderAt_pos [CharP K 2] [IsAlgClosed K] (n : ℕ) {q : ℤ} (hq : 0 < q) :
    (splitTorus K n).orderAt q = ⊥ := by
  let := splitTorus_finiteType K n
  exact (splitTorus_isSplitTorus K n).orderAt_pos_eq_bot (splitTorus_smooth K n) hq

end GeneralSplitTorus
end
end CharTwo.AffineGroup
