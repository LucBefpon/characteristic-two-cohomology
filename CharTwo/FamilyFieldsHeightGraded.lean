import CharTwo.FamilyFieldsHeight
import CharTwo.FamilyFieldsRow
import CharTwo.SymbolBiOrderPositiveAction

/-!
# The displayed height-graded Rees algebra isomorphism (`family.tex` lines 154–158)

Over an algebraically closed field of characteristic two, for every connected
reductive `G : AffineGroup K A`, flag `F : G.Flag`, root data `d : F.Data`, and
Theorem B height isomorphism `e : d.HeightIso (G.tateUntwist red.smooth)`, we
construct the explicit `G`-equivariant, `K[t]`-algebra, height-graded isomorphism
`gr_W (R^{(-1)}) ≃ₐ[Polynomial K] CartanRees d`
identifying `gr_W (R^{(-1)})` with `⨁_{λ ∈ Λ} ∇(λ) · t^{-d(λ)} · K[t] ⊆ C_G[t, t⁻¹]`.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data AddMonoidAlgebra
set_option autoImplicit false
set_option maxHeartbeats 750000

section MonomialDecomposition
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

/-- A single Laurent monomial `a · t^j` inside the `m`-th height stage of `R^{(-1)}`. -/
def familyHeightMon (m j : ℤ) (a : Untwist K G.T) (ha_ord : a ∈ G.uOrder (-j).toNat)
    (ha_ht : a ∈ d.W (G.tateUntwist red.smooth).rep m) :
    (d.heightFiltration (G.familyUntwist red.smooth)).space m :=
  ⟨G.uReesMon j ⟨a, ha_ord⟩, (mem_familyHeight_iff d red m _).mpr fun k => by
    by_cases hk : k = j
    · subst k
      rw [G.uReesCoeff_same]
      exact ha_ht
    · rw [G.uReesCoeff_other hk]
      exact Submodule.zero_mem _⟩

theorem familyHeightMon_val (m j : ℤ) (a : Untwist K G.T) (ha_ord : a ∈ G.uOrder (-j).toNat)
    (ha_ht : a ∈ d.W (G.tateUntwist red.smooth).rep m) :
    (familyHeightMon d red m j a ha_ord ha_ht).val = G.uReesMon j ⟨a, ha_ord⟩ := rfl

theorem familyHeightMon_coeff (m j k : ℤ) (a : Untwist K G.T) (ha_ord : a ∈ G.uOrder (-j).toNat)
    (ha_ht : a ∈ d.W (G.tateUntwist red.smooth).rep m) :
    G.uReesCoeff k (familyHeightMon d red m j a ha_ord ha_ht).val =
      if k = j then a else 0 := by
  rw [familyHeightMon_val]
  by_cases hk : k = j
  · subst k
    rw [ite_eq_left rfl, G.uReesCoeff_same]
  · rw [ite_eq_right hk, G.uReesCoeff_other hk]

theorem familyHeightMon_mul {m n i j : ℤ} {a b : Untwist K G.T}
    (ha_ord : a ∈ G.uOrder (-i).toNat) (ha_ht : a ∈ d.W (G.tateUntwist red.smooth).rep m)
    (hb_ord : b ∈ G.uOrder (-j).toNat) (hb_ht : b ∈ d.W (G.tateUntwist red.smooth).rep n) :
    (familyHeightMon d red m i a ha_ord ha_ht).val *
        (familyHeightMon d red n j b hb_ord hb_ht).val =
      (familyHeightMon d red (m + n) (i + j) (a * b)
        (G.uOrder_anti (by omega : (-(i + j)).toNat ≤ (-i).toNat + (-j).toNat)
          (G.uOrder_mul ha_ord hb_ord))
        (d.W_mul (G.tateUntwist red.smooth) ha_ht hb_ht)).val := by
  apply G.uReesEmbed_injective
  rw [map_mul, familyHeightMon_val, familyHeightMon_val, familyHeightMon_val,
    G.uReesEmbed_mon, G.uReesEmbed_mon, G.uReesEmbed_mon, single_mul_single]

theorem familyHeight_total (m : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    ∑ j ∈ x.val.val.val.coeff.support,
      familyHeightMon d red m j (G.uReesCoeff j x.val) (G.uReesCoeff_mem j x.val)
        ((mem_familyHeight_iff d red m x.val).mp x.property j) = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact G.uRees_total x.val

@[elab_as_elim] theorem familyHeight_induction (m : ℤ)
    {P : (d.heightFiltration (G.familyUntwist red.smooth)).space m → Prop}
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (mon : ∀ j a ha_ord ha_ht, P (familyHeightMon d red m j a ha_ord ha_ht)) : P x := by
  rw [← familyHeight_total d red m x]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero (fun _ _ => mon _ _ _ _)

end MonomialDecomposition

section HeightGraded
attribute [local instance] cartanReesPolynomial
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (red : G.Reductive) (e : d.HeightIso (G.tateUntwist red.smooth))

/-- Height-`m` Cartan symbol of the `t^j`-coefficient of `x ∈ W_m (R^{(-1)})`. -/
def coeffHeightSymb (m j : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) : d.Cartan :=
  e.equiv (d.leading (G.tateUntwist red.smooth) m (G.uReesCoeff j x.val)
    ((mem_familyHeight_iff d red m x.val).mp x.property j))

theorem coeffHeightSymb_support (m j : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) (i : d.Λ)
    (hi : (coeffHeightSymb red e m j x).val.coeff i ≠ 0) :
    d.height i.val = m ∧ -d.degree i.val ≤ j := by
  have hrow := (rowOrder_cartan_iff red e m (-j) (coeffHeightSymb red e m j x)).mp
    ⟨G.uReesCoeff j x.val, (mem_familyHeight_iff d red m x.val).mp x.property j,
      G.uReesCoeff_mem j x.val, rfl⟩ i hi
  exact ⟨hrow.1, by omega⟩

theorem coeffHeightSymb_zero_of_notMem (m j : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m)
    (hj : j ∉ x.val.val.val.coeff.support) : coeffHeightSymb red e m j x = 0 := by
  have hz : G.uReesCoeff j x.val = 0 := by
    rw [G.uReesCoeff_apply, Finsupp.notMem_support_iff.mp hj, map_zero]
  unfold coeffHeightSymb
  have hsub : (⟨G.uReesCoeff j x.val,
      (mem_familyHeight_iff d red m x.val).mp x.property j⟩ :
      (d.heightFiltration (G.tateUntwist red.smooth)).space m) = 0 := Subtype.ext hz
  change e.equiv ((d.heightFiltration (G.tateUntwist red.smooth)).term m ⟨_, _⟩) = 0
  rw [hsub, map_zero, map_zero]

private def familyHeightSymbolFun (m : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) : CartanRees d :=
  ⟨∑ j ∈ x.val.val.val.coeff.support, single j (coeffHeightSymb red e m j x), fun k i hk => by
    change laurentCartanCoeff d k i _ ≠ 0 at hk
    rw [map_sum] at hk
    obtain ⟨j, _, hjn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [laurentCartanCoeff_single] at hjn
    by_cases hkj : k = j
    · subst k
      rw [ite_eq_left rfl] at hjn
      exact (coeffHeightSymb_support red e m j x i hjn).2
    · exact (hjn (ite_eq_right hkj)).elim⟩

private theorem familyHeightSymbolFun_coeff (m j : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    (familyHeightSymbolFun red e m x).val.coeff j = coeffHeightSymb red e m j x := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun i => ?_
  change laurentCartanCoeff d j i (familyHeightSymbolFun red e m x).val = _
  unfold familyHeightSymbolFun
  rw [map_sum]
  by_cases hj : j ∈ x.val.val.val.coeff.support
  · rw [Finset.sum_eq_single_of_mem j hj]
    · rw [laurentCartanCoeff_single, ite_eq_left rfl]
    · intro k _ hkj
      rw [laurentCartanCoeff_single, ite_eq_right (Ne.symm hkj)]
  · rw [coeffHeightSymb_zero_of_notMem red e m j x hj]
    simp only [Subalgebra.coe_zero, coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [laurentCartanCoeff_single, ite_eq_right (fun (he : j = k) => hj (he ▸ hk))]

/-- Height-`m` symbol map `W_m (R^{(-1)}) →ₗ[K] CartanRees d`. -/
def familyHeightSymbol (m : ℤ) :
    (d.heightFiltration (G.familyUntwist red.smooth)).space m →ₗ[K] CartanRees d where
  toFun := familyHeightSymbolFun red e m
  map_add' x y := by
    apply CartanRees.ext
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun j => ?_
    rw [CartanRees.val_add, coeff_add, Finsupp.add_apply, familyHeightSymbolFun_coeff,
      familyHeightSymbolFun_coeff, familyHeightSymbolFun_coeff]
    unfold coeffHeightSymb
    rw [← map_add]
    congr 1
    change (d.heightFiltration (G.tateUntwist red.smooth)).term m _ =
      (d.heightFiltration (G.tateUntwist red.smooth)).term m _ +
      (d.heightFiltration (G.tateUntwist red.smooth)).term m _
    rw [← map_add]
    rfl
  map_smul' c x := by
    apply CartanRees.ext
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun j => ?_
    rw [RingHom.id_apply, CartanRees.val_smul, coeff_smul, Finsupp.smul_apply,
      familyHeightSymbolFun_coeff, familyHeightSymbolFun_coeff]
    unfold coeffHeightSymb
    rw [← map_smul]
    congr 1
    change (d.heightFiltration (G.tateUntwist red.smooth)).term m _ =
      c • (d.heightFiltration (G.tateUntwist red.smooth)).term m _
    rw [← map_smul]
    congr 1
    exact Subtype.ext (map_smul (G.uReesCoeff j) c x.val)

theorem familyHeightSymbol_coeff (m j : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    (familyHeightSymbol red e m x).val.coeff j = coeffHeightSymb red e m j x :=
  familyHeightSymbolFun_coeff red e m j x

theorem familyHeightSymbol_mon (m j : ℤ) (a : Untwist K G.T) (ha_ord : a ∈ G.uOrder (-j).toNat)
    (ha_ht : a ∈ d.W (G.tateUntwist red.smooth).rep m) :
    (familyHeightSymbol red e m (familyHeightMon d red m j a ha_ord ha_ht)).val =
      single j (e.equiv (d.leading (G.tateUntwist red.smooth) m a ha_ht)) := by
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun k => ?_
  rw [familyHeightSymbol_coeff, coeff_single]
  unfold coeffHeightSymb
  by_cases hk : k = j
  · subst k
    rw [Finsupp.single_eq_same]
    congr 2
    exact (familyHeightMon_coeff d red m j j a ha_ord ha_ht).trans (ite_eq_left rfl)
  · rw [Finsupp.single_eq_of_ne hk]
    have h0 : (⟨G.uReesCoeff k (familyHeightMon d red m j a ha_ord ha_ht).val,
        (mem_familyHeight_iff d red m _).mp (familyHeightMon d red m j a ha_ord ha_ht).property k⟩ :
        (d.heightFiltration (G.tateUntwist red.smooth)).space m) = 0 :=
      Subtype.ext ((familyHeightMon_coeff d red m j k a ha_ord ha_ht).trans (ite_eq_right hk))
    change e.equiv ((d.heightFiltration (G.tateUntwist red.smooth)).term m ⟨_, _⟩) = 0
    rw [h0, map_zero, map_zero]

theorem familyHeightSymbol_one :
    familyHeightSymbol red e 0 ⟨1, (d.heightFiltration (G.familyUntwist red.smooth)).one⟩ = 1 := by
  have h1 : (⟨1, (d.heightFiltration (G.familyUntwist red.smooth)).one⟩ :
      (d.heightFiltration (G.familyUntwist red.smooth)).space 0) =
      familyHeightMon d red 0 0 1
        (by rw [neg_zero, Int.toNat_zero, G.uOrder_zero]; exact Submodule.mem_top)
        (d.W_one (G.tateUntwist red.smooth)) := by
    apply Subtype.ext
    apply G.uReesEmbed_injective
    rw [familyHeightMon_val, G.uReesEmbed_mon, map_one, one_def]
  rw [h1]
  apply CartanRees.ext
  rw [familyHeightSymbol_mon]
  change single (0 : ℤ) (e.equiv ((d.heightFiltration (G.tateUntwist red.smooth)).term 0 ⟨1, _⟩)) = 1
  rw [(d.heightFiltration (G.tateUntwist red.smooth)).term_one, map_one, ← one_def]

theorem familyHeightSymbol_parameter :
    familyHeightSymbol red e 0 ⟨G.familyParameter, familyParameter_mem_W_zero d red⟩ =
      cartanReesParameter d := by
  have hp : (⟨G.familyParameter, familyParameter_mem_W_zero d red⟩ :
      (d.heightFiltration (G.familyUntwist red.smooth)).space 0) =
      familyHeightMon d red 0 1 1
        (by rw [Int.toNat_of_nonpos (by omega : -(1 : ℤ) ≤ 0), G.uOrder_zero]; exact Submodule.mem_top)
        (d.W_one (G.tateUntwist red.smooth)) := by
    apply Subtype.ext
    apply G.uReesEmbed_injective
    rw [familyHeightMon_val, G.uReesEmbed_mon]
    exact G.uReesEmbed_mon 1 ⟨1, by
      rw [Int.toNat_of_nonpos (by omega : -(1 : ℤ) ≤ 0), G.uOrder_zero]
      exact Submodule.mem_top⟩
  rw [hp]
  apply CartanRees.ext
  rw [familyHeightSymbol_mon]
  change single (1 : ℤ) (e.equiv ((d.heightFiltration (G.tateUntwist red.smooth)).term 0 ⟨1, _⟩)) =
    single (1 : ℤ) (1 : d.Cartan)
  rw [(d.heightFiltration (G.tateUntwist red.smooth)).term_one, map_one]

private def familyHeightProd (m n : ℤ) :
    (d.heightFiltration (G.familyUntwist red.smooth)).space m →ₗ[K]
    (d.heightFiltration (G.familyUntwist red.smooth)).space n →ₗ[K]
    (d.heightFiltration (G.familyUntwist red.smooth)).space (m + n) :=
  LinearMap.mk₂ K
    (fun x y => ⟨x.val * y.val, (d.heightFiltration _).mul x.property y.property⟩)
    (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
    (fun c x y => Subtype.ext (smul_mul_assoc c x.val y.val))
    (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
    (fun c x y => Subtype.ext (mul_smul_comm c x.val y.val))

theorem familyHeightSymbol_mul (m n : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m)
    (y : (d.heightFiltration (G.familyUntwist red.smooth)).space n) :
    familyHeightSymbol red e (m + n) ⟨x.val * y.val, (d.heightFiltration _).mul x.property y.property⟩ =
      familyHeightSymbol red e m x * familyHeightSymbol red e n y := by
  change familyHeightSymbol red e (m + n) (familyHeightProd red m n x y) = _
  induction x using familyHeight_induction d red m with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_mul]
  | mon i a ha_ord ha_ht =>
    induction y using familyHeight_induction d red n with
    | zero => simp only [map_zero, mul_zero]
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | mon j b hb_ord hb_ht =>
      apply CartanRees.ext
      have hprod : familyHeightProd red m n
          (familyHeightMon d red m i a ha_ord ha_ht)
          (familyHeightMon d red n j b hb_ord hb_ht) =
          familyHeightMon d red (m + n) (i + j) (a * b)
            (G.uOrder_anti (by omega : (-(i + j)).toNat ≤ (-i).toNat + (-j).toNat)
              (G.uOrder_mul ha_ord hb_ord))
            (d.W_mul (G.tateUntwist red.smooth) ha_ht hb_ht) :=
        Subtype.ext (familyHeightMon_mul d red ha_ord ha_ht hb_ord hb_ht)
      rw [hprod, CartanRees.val_mul, familyHeightSymbol_mon, familyHeightSymbol_mon,
        familyHeightSymbol_mon, single_mul_single, ← map_mul, d.leading_mul]

theorem familyHeightSymbol_zero (m : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    familyHeightSymbol red e m x = 0 ↔
      x.val ∈ (d.heightFiltration (G.familyUntwist red.smooth)).space (m - 1) := by
  change familyHeightSymbol red e m x = 0 ↔ x.val ∈ d.W (G.familyUntwist red.smooth).rep (m - 1)
  rw [mem_familyHeight_iff d red (m - 1)]
  constructor
  · intro hz j
    have hj : coeffHeightSymb red e m j x = 0 := by
      rw [← familyHeightSymbol_coeff red e m j x, hz, CartanRees.val_zero]
      simp
    exact (d.leading_zero_iff (G.tateUntwist red.smooth) _).mp (e.equiv.injective (hj.trans (map_zero _).symm))
  · intro hprev
    apply CartanRees.ext
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun j => ?_
    rw [familyHeightSymbol_coeff, CartanRees.val_zero]
    change coeffHeightSymb red e m j x = 0
    unfold coeffHeightSymb
    rw [(d.leading_zero_iff (G.tateUntwist red.smooth) _).mpr (hprev j), map_zero]

/-- Associated height-graded `K`-algebra map `gr_W (R^{(-1)}) →ₐ[K] CartanRees d`. -/
def familyHeightMapK : d.GrW (G.familyUntwist red.smooth) →ₐ[K] CartanRees d :=
  (d.heightFiltration (G.familyUntwist red.smooth)).descend
    (familyHeightSymbol red e)
    (familyHeightSymbol_one red e)
    (familyHeightSymbol_mul red e)
    (fun m x => (familyHeightSymbol_zero red e m x).mpr)

theorem familyHeightMapK_term (m : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    familyHeightMapK red e ((d.heightFiltration (G.familyUntwist red.smooth)).term m x) =
      familyHeightSymbol red e m x :=
  (d.heightFiltration (G.familyUntwist red.smooth)).descend_term _ _ _ _ m x

theorem familyHeightMapK_parameter :
    familyHeightMapK red e (grFamilyParameter d red) = cartanReesParameter d :=
  (familyHeightMapK_term red e 0 _).trans (familyHeightSymbol_parameter red e)

theorem familyHeightMapK_component (m : ℤ) (z : d.GrW (G.familyUntwist red.smooth))
    (j : ℤ) (i : d.Λ) :
    ((familyHeightMapK red e
        ((d.heightFiltration (G.familyUntwist red.smooth)).component m z)).val.coeff j).val.coeff i =
      if d.height i.val = m then ((familyHeightMapK red e z).val.coeff j).val.coeff i else 0 := by
  induction z using (d.heightFiltration (G.familyUntwist red.smooth)).induction with
  | zero =>
    rw [map_zero, map_zero, CartanRees.val_zero]
    simp
  | add z w hz hw =>
    simp only [map_add, CartanRees.val_add, coeff_add, Finsupp.add_apply, Subalgebra.coe_add, hz, hw]
    split <;> simp
  | hom r x =>
    by_cases hr : m = r
    · subst r
      rw [(d.heightFiltration _).component_term, familyHeightMapK_term]
      split
      · rfl
      · next hne =>
        by_contra hnz
        rw [familyHeightSymbol_coeff] at hnz
        exact hne (coeffHeightSymb_support red e m j x i hnz).1
    · rw [(d.heightFiltration _).component_other hr, map_zero, CartanRees.val_zero,
        familyHeightMapK_term]
      simp only [coeff_zero, Finsupp.zero_apply, Subalgebra.coe_zero]
      split
      · next hm =>
        symm
        by_contra hnz
        rw [familyHeightSymbol_coeff] at hnz
        have hht := (coeffHeightSymb_support red e r j x i hnz).1
        omega
      · rfl

theorem familyHeightMapK_injective : Function.Injective (familyHeightMapK red e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply (d.heightFiltration (G.familyUntwist red.smooth)).component_ext
  intro m
  rw [map_zero]
  have he : familyHeightMapK red e
      ((d.heightFiltration (G.familyUntwist red.smooth)).component m z) = 0 := by
    apply cartanRees_ext
    intro j i
    rw [familyHeightMapK_component red e m z j i, hz, CartanRees.val_zero]
    simp
  obtain ⟨x, hx⟩ := (d.heightFiltration (G.familyUntwist red.smooth)).component_mem m z
  rw [← hx, familyHeightMapK_term, familyHeightSymbol_zero] at he
  rw [← hx, (d.heightFiltration (G.familyUntwist red.smooth)).term_zero_iff]
  exact he

theorem familyHeightMapK_surjective : Function.Surjective (familyHeightMapK red e) := by
  intro f
  have hsingle : ∀ (j : ℤ) (i : d.Λ) (s : d.cartanFamily.space i) (hj : -d.degree i.val ≤ j),
      ∃ z : d.GrW (G.familyUntwist red.smooth),
        (familyHeightMapK red e z).val = single j (d.cartanFamily.incl i s) := by
    intro j i s hj
    have hcond : ∀ l : d.Λ, (d.cartanFamily.incl i s).val.coeff l ≠ 0 →
        d.height l.val = d.height i.val ∧ -j ≤ d.degree l.val := by
      intro l hl
      have hli : l = i := by
        by_contra hne
        exact hl ((cartanCoeff_incl d i l s).trans (ite_eq_right hne))
      subst l
      exact ⟨rfl, by omega⟩
    obtain ⟨y, hy_ht, hy_ord, hyeq⟩ :=
      (rowOrder_cartan_iff red e (d.height i.val) (-j) (d.cartanFamily.incl i s)).mpr hcond
    let x := familyHeightMon d red (d.height i.val) j y hy_ord hy_ht
    refine ⟨(d.heightFiltration (G.familyUntwist red.smooth)).term (d.height i.val) x, ?_⟩
    rw [familyHeightMapK_term, familyHeightSymbol_mon, hyeq]
  let S := f.val.coeff.support
  have hterm : ∀ j ∈ S, ∀ i ∈ (f.val.coeff j).val.coeff.support,
      ∃ z : d.GrW (G.familyUntwist red.smooth),
        (familyHeightMapK red e z).val =
          single j (d.cartanFamily.incl i (d.cartanFamily.component i (f.val.coeff j))) := by
    intro j _ i hi
    exact hsingle j i (d.cartanFamily.component i (f.val.coeff j))
      (f.property j i (Finsupp.mem_support_iff.mp hi))
  choose z hz using hterm
  refine ⟨∑ j ∈ S, ∑ i ∈ (f.val.coeff j).val.coeff.support,
      if hj : j ∈ S then if hi : i ∈ (f.val.coeff j).val.coeff.support then z j hj i hi else 0
      else 0, ?_⟩
  apply cartanRees_ext
  intro k l
  change cartanReesCoeff d k l (familyHeightMapK red e _) = cartanReesCoeff d k l f
  rw [map_sum, map_sum]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single_of_mem k hk]
    · rw [map_sum, map_sum]
      by_cases hl : l ∈ (f.val.coeff k).val.coeff.support
      · rw [Finset.sum_eq_single_of_mem l hl]
        · rw [dite_eq_left hk, dite_eq_left hl]
          change laurentCartanCoeff d k l (familyHeightMapK red e (z k hk l hl)).val = _
          rw [hz k hk l hl, laurentCartanCoeff_single, ite_eq_left rfl]
          exact (cartanCoeff_incl d l l _).trans (ite_eq_left rfl)
        · intro i hi hil
          rw [dite_eq_left hk, dite_eq_left hi]
          change laurentCartanCoeff d k l (familyHeightMapK red e (z k hk i hi)).val = 0
          rw [hz k hk i hi, laurentCartanCoeff_single, ite_eq_left rfl]
          exact (cartanCoeff_incl d i l _).trans (ite_eq_right (Ne.symm hil))
      · rw [cartanReesCoeff_apply, Finsupp.notMem_support_iff.mp hl]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [dite_eq_left hk, dite_eq_left hi]
        change laurentCartanCoeff d k l (familyHeightMapK red e (z k hk i hi)).val = 0
        rw [hz k hk i hi, laurentCartanCoeff_single, ite_eq_left rfl]
        exact (cartanCoeff_incl d i l _).trans (ite_eq_right (fun (he : l = i) => hl (he ▸ hi)))
    · intro j hj hjk
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [dite_eq_left hj, dite_eq_left hi]
      change laurentCartanCoeff d k l (familyHeightMapK red e (z j hj i hi)).val = 0
      rw [hz j hj i hi, laurentCartanCoeff_single, ite_eq_right (Ne.symm hjk)]
  · rw [cartanReesCoeff_apply, Finsupp.notMem_support_iff.mp hk]
    change _ = (0 : d.Cartan).val.coeff l
    simp only [Subalgebra.coe_zero, coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [dite_eq_left hj, dite_eq_left hi]
    change laurentCartanCoeff d k l (familyHeightMapK red e (z j hj i hi)).val = 0
    rw [hz j hj i hi, laurentCartanCoeff_single, ite_eq_right (fun (he : k = j) => hk (he ▸ hj))]

/-- Height-graded `K`-algebra isomorphism `gr_W (R^{(-1)}) ≃ₐ[K] CartanRees d`. -/
def familyHeightEquivKOf : d.GrW (G.familyUntwist red.smooth) ≃ₐ[K] CartanRees d :=
  AlgEquiv.ofBijective (familyHeightMapK red e)
    ⟨familyHeightMapK_injective red e, familyHeightMapK_surjective red e⟩

theorem familyHeightEquivKOf_term (m : ℤ)
    (x : (d.heightFiltration (G.familyUntwist red.smooth)).space m) :
    familyHeightEquivKOf red e ((d.heightFiltration (G.familyUntwist red.smooth)).term m x) =
      familyHeightSymbol red e m x :=
  familyHeightMapK_term red e m x

theorem familyHeightEquivKOf_parameter :
    familyHeightEquivKOf red e (grFamilyParameter d red) = cartanReesParameter d :=
  familyHeightMapK_parameter red e

/-- The isomorphism preserves the exact height grading on `gr_W (R^{(-1)})`. -/
theorem familyHeightEquivKOf_grade (m : ℤ) (z : d.GrW (G.familyUntwist red.smooth)) :
    familyHeightEquivKOf red e z ∈ cartanReesHeightPiece d m ↔
      z ∈ (d.heightFiltration (G.familyUntwist red.smooth)).grade m := by
  constructor
  · intro hz
    apply (d.heightFiltration (G.familyUntwist red.smooth)).mem_grade_iff.mpr
    apply (familyHeightEquivKOf red e).injective
    apply cartanRees_ext
    intro j i
    change ((familyHeightMapK red e
        ((d.heightFiltration (G.familyUntwist red.smooth)).component m z)).val.coeff j).val.coeff i = _
    rw [familyHeightMapK_component red e m z j i]
    split
    · rfl
    · next hne => exact (hz j i hne).symm
  · rintro ⟨x, rfl⟩ j i hi
    change ((familyHeightMapK red e
        ((d.heightFiltration (G.familyUntwist red.smooth)).term m x)).val.coeff j).val.coeff i = 0
    rw [familyHeightMapK_term, familyHeightSymbol_coeff]
    by_contra hnz
    exact hi (coeffHeightSymb_support red e m j x i hnz).1

/-- The displayed `K[t]`-algebra isomorphism `gr_W (R^{(-1)}) ≃ₐ[Polynomial K] CartanRees d`
(`family.tex` lines 154–158). -/
def familyHeightEquivOf : GrWFamily d red ≃ₐ[Polynomial K] CartanRees d :=
  AlgEquiv.ofBijective
    ({ __ := (familyHeightEquivKOf red e).toAlgHom.comp (GrWFamily.of d red).symm.toAlgHom
       commutes' := fun p => by
         rw [GrWFamily.algebraMap_eq]
         change (familyHeightEquivKOf red e).toAlgHom (Polynomial.aeval (grFamilyParameter d red) p) =
           Polynomial.aeval (cartanReesParameter d) p
         rw [← familyHeightEquivKOf_parameter red e]
         exact (Polynomial.aeval_algHom_apply (familyHeightEquivKOf red e).toAlgHom
           (grFamilyParameter d red) p).symm } :
      GrWFamily d red →ₐ[Polynomial K] CartanRees d)
    ((familyHeightEquivKOf red e).bijective.comp (GrWFamily.of d red).symm.bijective)

theorem familyHeightEquivOf_apply (z : d.GrW (G.familyUntwist red.smooth)) :
    familyHeightEquivOf red e (GrWFamily.of d red z) = familyHeightEquivKOf red e z := rfl

end HeightGraded

section RationalAction
attribute [local instance] cartanReesPolynomial
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- The canonical rational `G`-action on `CartanRees d`: `t` is fixed and each `∇(λ)`-section
coefficient transforms by ordinary left translation. -/
def CartanReesTranslates (Z : G.AlgebraAction (CartanRees d)) : Prop :=
  ∀ (g : G.Point K) (f : CartanRees d) (j : ℤ) (i : d.Λ) (y : G.Point K),
    ((Z.act g f).val.coeff j).val.coeff i y = (f.val.coeff j).val.coeff i (g⁻¹ * y)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cartanReesTranslates_unique {Z T : G.AlgebraAction (CartanRees d)}
    (hZ : CartanReesTranslates d Z) (hT : CartanReesTranslates d T) (hd : G.separating) :
    Z.ρ = T.ρ := by
  apply AlgebraAction.ext_points hd
  intro g
  apply AlgHom.ext
  intro f
  apply cartanRees_ext
  intro j i
  exact funext fun y => (hZ g f j i y).trans (hT g f j i y).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- `G` fixes `K[t]` under the translation action on `CartanRees d`. -/
theorem CartanReesTranslates.smul_polynomial {Z : G.AlgebraAction (CartanRees d)}
    (hZ : CartanReesTranslates d Z) (g : G.Point K) (p : Polynomial K) (f : CartanRees d) :
    Z.act g (p • f) = p • Z.act g f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | monomial n c =>
    apply cartanRees_ext
    intro j i
    funext y
    rw [hZ g _ j i y, cartanRees_monomial_coeff, cartanRees_monomial_coeff, Pi.smul_apply,
      Pi.smul_apply, hZ g f (j - n) i y]

variable {d} (red : G.Reductive) (e : d.HeightIso (G.tateUntwist red.smooth))

/-- Rational `G`-equivariance of `gr_W (R^{(-1)}) ≃ₐ[Polynomial K] CartanRees d`:
the induced rational action on `gr_W (R^{(-1)})` corresponds (with `TestMap` in both
directions over arbitrary test algebras) to the left-translation `K[t]`-linear action
on `CartanRees d`. -/
theorem familyHeight_rational :
    ∃ (Y : G.AlgebraAction (d.GrW (G.familyUntwist red.smooth)))
      (Z : G.AlgebraAction (CartanRees d)),
      (d.heightFiltration (G.familyUntwist red.smooth)).Induced (G.familyUntwist red.smooth) Y ∧
      CartanReesTranslates d Z ∧
      Y.Equivariant Z (familyHeightEquivKOf red e).toAlgHom ∧
      Representation.TestMap Y.rep Z.rep (familyHeightEquivKOf red e).toLinearMap ∧
      Representation.TestMap Z.rep Y.rep (familyHeightEquivKOf red e).symm.toLinearMap := by
  have hstab : ∀ m : ℤ, Symbol.Weights.Stable (G.familyUntwist red.smooth).rep.onPoints
      ((d.heightFiltration (G.familyUntwist red.smooth)).space m) :=
    fun m => (d.split (G.familyUntwist red.smooth).rep).level_stable m
  obtain ⟨Y, Z, hY, hEq, hTest⟩ :=
    (d.heightFiltration (G.familyUntwist red.smooth)).induced_on (C := CartanRees d)
      (G.familyUntwist red.smooth) (familyHeightEquivKOf red e)
      (G.separating_of_smooth red.smooth) hstab
  refine ⟨Y, Z, hY, ?_, hEq, hTest⟩
  intro g f j i y
  obtain ⟨z, rfl⟩ := (familyHeightEquivKOf red e).surjective f
  let eval : CartanRees d →ₗ[K] K := (LinearMap.proj y).comp (cartanReesCoeff d j i)
  let eval' : CartanRees d →ₗ[K] K := (LinearMap.proj (g⁻¹ * y)).comp (cartanReesCoeff d j i)
  change eval (Z.act g (familyHeightEquivKOf red e z)) = eval' (familyHeightEquivKOf red e z)
  induction z using (d.heightFiltration (G.familyUntwist red.smooth)).induction with
  | zero => simp
  | add x w hx hw => simp only [map_add, hx, hw]
  | hom m x =>
    obtain ⟨hs, hx⟩ := hY m x (G.pointDual g)
    have hact : Z.act g (familyHeightEquivKOf red e
          ((d.heightFiltration (G.familyUntwist red.smooth)).term m x)) =
        familyHeightEquivKOf red e
          ((d.heightFiltration (G.familyUntwist red.smooth)).term m ⟨_, hs⟩) :=
      (hEq.on_act g _).trans (congrArg (familyHeightEquivKOf red e) ((Y.act_apply g _).trans hx))
    rw [hact, familyHeightEquivKOf_term, familyHeightEquivKOf_term]
    change ((familyHeightSymbol red e m ⟨_, hs⟩).val.coeff j).val.coeff i y =
      ((familyHeightSymbol red e m x).val.coeff j).val.coeff i (g⁻¹ * y)
    rw [familyHeightSymbol_coeff, familyHeightSymbol_coeff]
    unfold coeffHeightSymb
    have hcoeff : G.uReesCoeff j ((G.familyUntwist red.smooth).rep.action (G.pointDual g) x.val) =
        (G.tateUntwist red.smooth).act g (G.uReesCoeff j x.val) :=
      (congrArg (G.uReesCoeff j) ((G.familyUntwist red.smooth).act_apply g x.val).symm).trans
        (G.familyUntwist_coeff red.smooth g x.val j)
    have heq_sub :
        (⟨G.uReesCoeff j ((G.familyUntwist red.smooth).rep.action (G.pointDual g) x.val),
            (mem_familyHeight_iff d red m _).mp hs j⟩ :
            d.W (G.tateUntwist red.smooth).rep m) =
        ⟨(G.tateUntwist red.smooth).act g (G.uReesCoeff j x.val),
          d.W_act (G.tateUntwist red.smooth) ((mem_familyHeight_iff d red m x.val).mp x.property j) g⟩ :=
      Subtype.ext hcoeff
    change (e.equiv ((d.heightFiltration (G.tateUntwist red.smooth)).term m _)).val.coeff i y = _
    erw [heq_sub]
    exact e.action m (G.uReesCoeff j x.val)
      ((mem_familyHeight_iff d red m x.val).mp x.property j) g i y

/-- Canonical `K[t]`-algebra isomorphism `gr_W (R^{(-1)}) ≃ₐ[Polynomial K] CartanRees d`
associated to `d.tateRows red`. -/
def familyHeightEquiv (d : F.Data) (red : G.Reductive) :
    GrWFamily d red ≃ₐ[Polynomial K] CartanRees d :=
  familyHeightEquivOf red (d.tateRows red)

/-- Bundled displayed height-graded Rees algebra theorem (`family.tex` lines 154–158). -/
structure DisplayedHeightGraded (d : F.Data) (red : G.Reductive) : Prop where
  coeff_height : ∀ m : ℤ, d.W (G.familyUntwist red.smooth).rep m = familyCoeffHeight d red m
  internal_sum : DirectSum.IsInternal (cartanReesSummand d)
  iso : ∃ (φ : GrWFamily d red ≃ₐ[Polynomial K] CartanRees d)
    (Y : G.AlgebraAction (d.GrW (G.familyUntwist red.smooth)))
    (Z : G.AlgebraAction (CartanRees d)),
    (∀ m z, φ (GrWFamily.of d red z) ∈ cartanReesHeightPiece d m ↔
      z ∈ (d.heightFiltration (G.familyUntwist red.smooth)).grade m) ∧
    (d.heightFiltration (G.familyUntwist red.smooth)).Induced (G.familyUntwist red.smooth) Y ∧
    CartanReesTranslates d Z ∧
    Y.Equivariant Z ((φ.restrictScalars K).toAlgHom.comp (GrWFamily.of d red).toAlgHom) ∧
    Representation.TestMap Y.rep Z.rep
      ((φ.restrictScalars K).toLinearMap.comp (GrWFamily.of d red).toLinearMap) ∧
    Representation.TestMap Z.rep Y.rep
      ((GrWFamily.of d red).symm.toLinearMap.comp (φ.restrictScalars K).symm.toLinearMap)

theorem displayedHeightGraded (d : F.Data) (red : G.Reductive) :
    DisplayedHeightGraded d red := by
  obtain ⟨Y, Z, hY, hZ, hEq, hT1, hT2⟩ := familyHeight_rational red (d.tateRows red)
  exact ⟨familyHeight_eq_coeffHeight d red, cartanRees_isInternal d,
    familyHeightEquivOf red (d.tateRows red), Y, Z,
    familyHeightEquivKOf_grade red (d.tateRows red), hY, hZ, hEq, hT1, hT2⟩

end RationalAction

end
end CharTwo.FamilyFields
