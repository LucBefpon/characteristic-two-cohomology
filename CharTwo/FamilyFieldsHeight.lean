import CharTwo.SymbolBiOrderPositive
import CharTwo.SymbolBiOrderPowers
import Mathlib.Algebra.DirectSum.Internal

/-!
# Coefficientwise height filtration on `R^{(-1)}` and the subalgebra `CartanRees d`

1. We define the coefficientwise height filtration on `G.familyUntwist red.smooth`
   and prove it coincides identically with the intrinsic height filtration
   `d.W (G.familyUntwist red.smooth).rep m` (the largest rational `G`-submodule
   whose weights have height `≤ m`).
2. We equip `GrWFamily d red` (a wrapper around `d.GrW (G.familyUntwist red.smooth)`
   avoiding any clash with the `Increasing.polynomialAlgebra` instance on `J.rees`)
   with its canonical `Polynomial K`-algebra structure via the height-`0` class of
   `G.familyParameter`.
3. Inside `LaurentPolynomial d.Cartan` (`AddMonoidAlgebra d.Cartan ℤ`), we define the
   concrete `Polynomial K`-subalgebra
   `CartanRees d = ⨁_{λ ∈ d.Λ} d.nabla λ · t^{-d(λ)} · K[t]`
   (`family.tex` lines 155–158), prove its internal `K[t]`-module direct-sum
   decomposition, and verify section multiplication on its generators.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data AddMonoidAlgebra
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

section FamilyHeight
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]

theorem uReesCoeff_familyParameter (G : AffineGroup K A) (j : ℤ) :
    G.uReesCoeff j G.familyParameter = if j = 1 then 1 else 0 := by
  rw [G.uReesCoeff_apply]
  change Untwist.of K G.T ((single (1 : ℤ) (1 : G.T)).coeff j) = _
  rw [coeff_single]
  by_cases hj : j = 1
  · subst j
    rw [Finsupp.single_eq_same, ite_eq_left rfl]
    rfl
  · rw [Finsupp.single_eq_of_ne hj, ite_eq_right hj]
    rfl

theorem uReesCoeff_familyParameter_mul (G : AffineGroup K A)
    (x : Untwist K G.tateRees) (j : ℤ) :
    G.uReesCoeff j (G.familyParameter * x) = G.uReesCoeff (j - 1) x := by
  rw [← G.uReesEmbed_coeff, map_mul]
  have hp : G.uReesEmbed G.familyParameter = single (1 : ℤ) (1 : Untwist K G.T) :=
    G.uReesEmbed_mon 1 ⟨1, by
      rw [Int.toNat_of_nonpos (by omega : -(1 : ℤ) ≤ 0), G.uOrder_zero]
      exact Submodule.mem_top⟩
  rw [hp, ← G.uReesEmbed_coeff]
  exact (congrArg (single (1 : ℤ) (1 : Untwist K G.T) * G.uReesEmbed x).coeff
    (by omega : j = 1 + (j - 1))).trans
    ((coeff_single_mul_add (G.uReesEmbed x) (1 : Untwist K G.T) 1 (j - 1)).trans (one_mul _))

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

/-- The coefficientwise height filtration on `Untwist K G.tateRees`:
`f ∈ familyCoeffHeight d red m` iff every Laurent coefficient `t^j` of `f` lies in
`W_m (T_G^{(-1)})`. -/
def familyCoeffHeight (m : ℤ) : Submodule K (Untwist K G.tateRees) :=
  ⨅ j : ℤ, (d.tateLevel red m).comap (G.uReesCoeff j)

theorem mem_familyCoeffHeight (m : ℤ) (x : Untwist K G.tateRees) :
    x ∈ familyCoeffHeight d red m ↔ ∀ j : ℤ, G.uReesCoeff j x ∈ d.tateLevel red m :=
  Submodule.mem_iInf _

/-- The intrinsic height filtration `d.W (G.familyUntwist red.smooth).rep m` (the largest
rational `G`-submodule all of whose weights have height `≤ m`) coincides with the
coefficientwise height filtration (`family.tex` line 159). -/
theorem familyHeight_eq_coeffHeight (m : ℤ) :
    d.W (G.familyUntwist red.smooth).rep m = familyCoeffHeight d red m := by
  apply le_antisymm
  · intro x hx
    rw [mem_familyCoeffHeight]
    intro j
    exact (d.split (G.familyUntwist red.smooth).rep).level_map
      (d.split (G.tateUntwist red.smooth).rep) (G.uReesCoeff j)
      (fun g z => by
        rw [AlgebraAction.act_rep, AlgebraAction.act_rep]
        exact G.familyUntwist_coeff red.smooth g z j)
      hx
  · apply d.W_maximal
    · intro g x hx
      rw [mem_familyCoeffHeight] at hx ⊢
      intro j
      rw [AlgebraAction.act_rep, G.familyUntwist_coeff]
      exact d.W_act (G.tateUntwist red.smooth) (hx j) g
    · intro a x hx hxw hx0
      obtain ⟨j, hj⟩ : ∃ j : ℤ, G.uReesCoeff j x ≠ 0 := by
        by_contra! hall
        exact hx0 (G.uRees_ext fun j => (hall j).trans (map_zero _).symm)
      have hcw : G.uReesCoeff j x ∈ d.weight (G.tateUntwist red.smooth).rep a := by
        rw [d.weights.mem_eig] at hxw ⊢
        intro t ht
        rw [AlgebraAction.act_rep, ← G.familyUntwist_coeff, ← AlgebraAction.act_rep,
          hxw t ht, map_smul]
      exact d.W_weight (G.tateUntwist red.smooth).rep ((mem_familyCoeffHeight d red m x).mp hx j)
        hcw hj

theorem mem_familyHeight_iff (m : ℤ) (x : Untwist K G.tateRees) :
    x ∈ d.W (G.familyUntwist red.smooth).rep m ↔
      ∀ j : ℤ, G.uReesCoeff j x ∈ d.W (G.tateUntwist red.smooth).rep m := by
  rw [familyHeight_eq_coeffHeight d red m, mem_familyCoeffHeight]

theorem familyParameter_mem_W_zero :
    G.familyParameter ∈ d.W (G.familyUntwist red.smooth).rep 0 := by
  rw [mem_familyHeight_iff d red 0]
  intro j
  rw [uReesCoeff_familyParameter]
  split
  · exact d.W_one (G.tateUntwist red.smooth)
  · exact Submodule.zero_mem _

/-- The height-`0` class of the Rees parameter `t` in `gr_W(R^{(-1)})`. -/
def grFamilyParameter : d.GrW (G.familyUntwist red.smooth) :=
  d.leading (G.familyUntwist red.smooth) 0 G.familyParameter (familyParameter_mem_W_zero d red)

/-- Copy of `d.GrW (G.familyUntwist red.smooth)` equipped with its `Polynomial K`-algebra
structure via `X ↦ grFamilyParameter d red` (distinct from the filtration-shift parameter). -/
def GrWFamily := d.GrW (G.familyUntwist red.smooth)

namespace GrWFamily

instance : CommRing (GrWFamily d red) :=
  inferInstanceAs (CommRing (d.GrW (G.familyUntwist red.smooth)))

instance : Algebra K (GrWFamily d red) :=
  inferInstanceAs (Algebra K (d.GrW (G.familyUntwist red.smooth)))

/-- Underlying `K`-algebra identification `d.GrW (G.familyUntwist red.smooth) ≃ₐ[K] GrWFamily d red`. -/
def of : d.GrW (G.familyUntwist red.smooth) ≃ₐ[K] GrWFamily d red := AlgEquiv.refl

instance : Algebra (Polynomial K) (GrWFamily d red) :=
  (Polynomial.aeval (of d red (grFamilyParameter d red))).toRingHom.toAlgebra

instance : IsScalarTower K (Polynomial K) (GrWFamily d red) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    (Polynomial.aeval_C (of d red (grFamilyParameter d red)) c).symm

theorem algebraMap_X :
    algebraMap (Polynomial K) (GrWFamily d red) Polynomial.X =
      of d red (grFamilyParameter d red) :=
  Polynomial.aeval_X _

theorem algebraMap_eq (p : Polynomial K) :
    algebraMap (Polynomial K) (GrWFamily d red) p =
      of d red (Polynomial.aeval (grFamilyParameter d red) p) := rfl

end GrWFamily

end FamilyHeight

section CartanRees
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

/-- Linear map reading the `(t^j, λ)`-coefficient of an element of `C_G[t, t⁻¹]`. -/
def laurentCartanCoeff (j : ℤ) (i : d.Λ) :
    AddMonoidAlgebra d.Cartan ℤ →ₗ[K] (G.Point K → K) where
  toFun f := (f.coeff j).val.coeff i
  map_add' x y := by
    rw [coeff_add, Finsupp.add_apply, Subalgebra.coe_add, coeff_add, Finsupp.add_apply]
  map_smul' c x := by
    rw [coeff_smul, Finsupp.smul_apply, Subalgebra.coe_smul, coeff_smul, Finsupp.smul_apply,
      RingHom.id_apply]

theorem laurentCartanCoeff_apply (j : ℤ) (i : d.Λ) (f : AddMonoidAlgebra d.Cartan ℤ) :
    laurentCartanCoeff d j i f = (f.coeff j).val.coeff i := rfl

theorem laurentCartanCoeff_single (j k : ℤ) (i : d.Λ) (a : d.Cartan) :
    laurentCartanCoeff d j i (single k a) = if j = k then a.val.coeff i else 0 := by
  rw [laurentCartanCoeff_apply, coeff_single]
  by_cases hjk : j = k
  · subst j; simp
  · rw [Finsupp.single_eq_of_ne hjk, ite_eq_right hjk]; simp

/-- Linear map reading the `λ`-coefficient of an element of `d.Cartan`. -/
def cartanCoeff (i : d.Λ) : d.Cartan →ₗ[K] (G.Point K → K) where
  toFun a := a.val.coeff i
  map_add' x y := by rw [Subalgebra.coe_add, coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [Subalgebra.coe_smul, coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

theorem cartanCoeff_incl (i l : d.Λ) (s : d.cartanFamily.space i) :
    cartanCoeff d l (d.cartanFamily.incl i s) = if l = i then s.val else 0 := by
  change (single i s.val).coeff l = _
  rw [coeff_single]
  by_cases hli : l = i
  · subst l; simp
  · rw [Finsupp.single_eq_of_ne hli, ite_eq_right hli]

private theorem cartan_shift_mul {i j : ℤ} {a b : d.Cartan}
    (ha : ∀ α : d.Λ, a.val.coeff α ≠ 0 → -d.degree α.val ≤ i)
    (hb : ∀ β : d.Λ, b.val.coeff β ≠ 0 → -d.degree β.val ≤ j)
    (γ : d.Λ) (hγ : (a * b).val.coeff γ ≠ 0) : -d.degree γ.val ≤ i + j := by
  by_contra hlt
  apply hγ
  change cartanCoeff d γ (a * b) = 0
  rw [← d.cartanFamily.total a, ← d.cartanFamily.total b, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [d.cartanFamily.incl_mul, cartanCoeff_incl]
  have hne : γ ≠ α + β := by
    intro he
    have ha' := ha α (Finsupp.mem_support_iff.mp hα)
    have hb' := hb β (Finsupp.mem_support_iff.mp hβ)
    rw [he, AddSubmonoid.coe_add, d.degree_add] at hlt
    omega
  exact ite_eq_right hne

/-- The concrete `K`-subalgebra `⨁_{λ ∈ Λ} ∇(λ) · t^{-d(λ)} · K[t]` inside
`LaurentPolynomial d.Cartan = AddMonoidAlgebra d.Cartan ℤ` (`family.tex` lines 155–158). -/
def cartanReesSubalgebra : Subalgebra K (AddMonoidAlgebra d.Cartan ℤ) where
  carrier := {f | ∀ (j : ℤ) (i : d.Λ), (f.coeff j).val.coeff i ≠ 0 → -d.degree i.val ≤ j}
  zero_mem' j i h := (h (by simp)).elim
  one_mem' j i h := by
    rw [one_def, coeff_single] at h
    by_cases hj : j = 0
    · subst j
      rw [Finsupp.single_eq_same] at h
      have h1 : (1 : d.Cartan).val = single (0 : d.Λ) (1 : G.Point K → K) := rfl
      rw [h1, coeff_single] at h
      by_cases hi : i = 0
      · subst i
        rw [AddSubmonoid.coe_zero, d.degree_zero, neg_zero]
      · exact (h (Finsupp.single_eq_of_ne hi)).elim
    · rw [Finsupp.single_eq_of_ne hj] at h
      exact (h (by simp)).elim
  add_mem' {f g} hf hg j i h := by
    rw [coeff_add, Finsupp.add_apply, Subalgebra.coe_add, coeff_add, Finsupp.add_apply] at h
    by_cases h1 : (f.coeff j).val.coeff i = 0
    · rw [h1, zero_add] at h
      exact hg j i h
    · exact hf j i h1
  mul_mem' {f g} hf hg k γ hγ := by
    by_contra hlt
    apply hγ
    change laurentCartanCoeff d k γ (f * g) = 0
    rw [← sum_coeff_single f, ← sum_coeff_single g, Finsupp.sum, Finsupp.sum,
      Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [single_mul_single, laurentCartanCoeff_single]
    by_cases hk : k = i + j
    · subst k
      rw [ite_eq_left rfl]
      by_contra hne
      exact hlt (cartan_shift_mul d (hf i) (hg j) γ hne)
    · exact ite_eq_right hk
  algebraMap_mem' c j i h := by
    have hmap : algebraMap K (AddMonoidAlgebra d.Cartan ℤ) c =
        single (0 : ℤ) (algebraMap K d.Cartan c) := rfl
    rw [hmap, coeff_single] at h
    by_cases hj : j = 0
    · subst j
      rw [Finsupp.single_eq_same] at h
      have hc : (algebraMap K d.Cartan c).val = single (0 : d.Λ) (algebraMap K (G.Point K → K) c) :=
        rfl
      rw [hc, coeff_single] at h
      by_cases hi : i = 0
      · subst i
        rw [AddSubmonoid.coe_zero, d.degree_zero, neg_zero]
      · exact (h (Finsupp.single_eq_of_ne hi)).elim
    · rw [Finsupp.single_eq_of_ne hj] at h
      exact (h (by simp)).elim

/-- The displayed height-graded Rees algebra `⨁_{λ ∈ Λ} ∇(λ) · t^{-d(λ)} · K[t]`
inside `C_G[t, t⁻¹]`. -/
structure CartanRees where
  val : AddMonoidAlgebra d.Cartan ℤ
  property : val ∈ cartanReesSubalgebra d

namespace CartanRees

private theorem neg_mem {x : AddMonoidAlgebra d.Cartan ℤ} (hx : x ∈ cartanReesSubalgebra d) :
    -x ∈ cartanReesSubalgebra d := by
  rw [← neg_one_smul K x]
  exact Subalgebra.smul_mem (cartanReesSubalgebra d) hx (-1 : K)

private theorem sub_mem {x y : AddMonoidAlgebra d.Cartan ℤ}
    (hx : x ∈ cartanReesSubalgebra d) (hy : y ∈ cartanReesSubalgebra d) :
    x - y ∈ cartanReesSubalgebra d := by
  rw [sub_eq_add_neg]
  exact Subalgebra.add_mem (cartanReesSubalgebra d) hx (neg_mem d hy)

private theorem zsmul_mem {x : AddMonoidAlgebra d.Cartan ℤ} (hx : x ∈ cartanReesSubalgebra d)
    (n : ℤ) : n • x ∈ cartanReesSubalgebra d := by
  rw [← Int.cast_smul_eq_zsmul K n x]
  exact Subalgebra.smul_mem (cartanReesSubalgebra d) hx (n : K)

private theorem intCast_mem (n : ℤ) :
    (n : AddMonoidAlgebra d.Cartan ℤ) ∈ cartanReesSubalgebra d := by
  have h : algebraMap K (AddMonoidAlgebra d.Cartan ℤ) (n : K) = (n : AddMonoidAlgebra d.Cartan ℤ) :=
    map_intCast _ n
  rw [← h]
  exact Subalgebra.algebraMap_mem (cartanReesSubalgebra d) (n : K)

theorem ext {d : F.Data} {f g : CartanRees d} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

theorem val_injective : Function.Injective (CartanRees.val (d := d)) := fun _ _ h => ext h

instance : Zero (CartanRees d) := ⟨⟨0, Subalgebra.zero_mem _⟩⟩
instance : One (CartanRees d) := ⟨⟨1, Subalgebra.one_mem _⟩⟩
instance : Add (CartanRees d) := ⟨fun x y => ⟨x.val + y.val, Subalgebra.add_mem _ x.property y.property⟩⟩
instance : Neg (CartanRees d) := ⟨fun x => ⟨-x.val, neg_mem d x.property⟩⟩
instance : Sub (CartanRees d) := ⟨fun x y => ⟨x.val - y.val, sub_mem d x.property y.property⟩⟩
instance : Mul (CartanRees d) := ⟨fun x y => ⟨x.val * y.val, Subalgebra.mul_mem _ x.property y.property⟩⟩
instance : SMul ℕ (CartanRees d) := ⟨fun n x => ⟨n • x.val, Subalgebra.nsmul_mem _ x.property n⟩⟩
instance : SMul ℤ (CartanRees d) := ⟨fun n x => ⟨n • x.val, zsmul_mem d x.property n⟩⟩
instance : Pow (CartanRees d) ℕ := ⟨fun x n => ⟨x.val ^ n, Subalgebra.pow_mem _ x.property n⟩⟩
instance : NatCast (CartanRees d) := ⟨fun n => ⟨n, Subalgebra.natCast_mem _ n⟩⟩
instance : IntCast (CartanRees d) := ⟨fun n => ⟨n, intCast_mem d n⟩⟩

instance : CommRing (CartanRees d) :=
  (val_injective d).commRing CartanRees.val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

instance : SMul K (CartanRees d) := ⟨fun c x => ⟨c • x.val, Subalgebra.smul_mem _ x.property c⟩⟩

instance : Algebra K (CartanRees d) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap K _ c, Subalgebra.algebraMap_mem _ c⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ => ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ => ext (map_add _ _ _) }
  commutes' _ _ := ext (Algebra.commutes _ _)
  smul_def' _ _ := ext (Algebra.smul_def _ _)

/-- `K`-algebra embedding `CartanRees d →ₐ[K] C_G[t, t⁻¹]`. -/
def valHom : CartanRees d →ₐ[K] AddMonoidAlgebra d.Cartan ℤ where
  toFun := CartanRees.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem val_zero : (0 : CartanRees d).val = 0 := rfl
theorem val_one : (1 : CartanRees d).val = 1 := rfl
theorem val_add {d : F.Data} (f g : CartanRees d) : (f + g).val = f.val + g.val := rfl
theorem val_mul {d : F.Data} (f g : CartanRees d) : (f * g).val = f.val * g.val := rfl
theorem val_smul {d : F.Data} (c : K) (f : CartanRees d) : (c • f).val = c • f.val := rfl
theorem val_mk (f : AddMonoidAlgebra d.Cartan ℤ) (hf : f ∈ cartanReesSubalgebra d) :
    (CartanRees.mk f hf).val = f := rfl

end CartanRees

theorem mem_cartanRees (f : AddMonoidAlgebra d.Cartan ℤ) :
    f ∈ cartanReesSubalgebra d ↔
      ∀ (j : ℤ) (i : d.Λ), (f.coeff j).val.coeff i ≠ 0 → -d.degree i.val ≤ j := Iff.rfl

/-- Linear map reading the `(t^j, λ)`-coefficient of an element of `CartanRees d`. -/
def cartanReesCoeff (j : ℤ) (i : d.Λ) : CartanRees d →ₗ[K] (G.Point K → K) :=
  (laurentCartanCoeff d j i).comp (CartanRees.valHom d).toLinearMap

theorem cartanReesCoeff_apply (j : ℤ) (i : d.Λ) (f : CartanRees d) :
    cartanReesCoeff d j i f = (f.val.coeff j).val.coeff i := rfl

theorem cartanRees_ext {f g : CartanRees d}
    (h : ∀ (j : ℤ) (i : d.Λ), (f.val.coeff j).val.coeff i = (g.val.coeff j).val.coeff i) :
    f = g :=
  CartanRees.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun j =>
    Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun i => h j i

/-- The parameter `t = single 1 1` inside `CartanRees d`. -/
def cartanReesParameter : CartanRees d :=
  ⟨single (1 : ℤ) (1 : d.Cartan), fun j i h => by
    rw [coeff_single] at h
    by_cases hj : j = 1
    · subst j
      rw [Finsupp.single_eq_same] at h
      have h1 : (1 : d.Cartan).val = single (0 : d.Λ) (1 : G.Point K → K) := rfl
      rw [h1, coeff_single] at h
      by_cases hi : i = 0
      · subst i
        rw [AddSubmonoid.coe_zero, d.degree_zero, neg_zero]
        omega
      · exact (h (Finsupp.single_eq_of_ne hi)).elim
    · rw [Finsupp.single_eq_of_ne hj] at h
      exact (h (by simp)).elim⟩

/-- The canonical `Polynomial K`-algebra structure on `CartanRees d` sending `X ↦ t`. -/
@[instance_reducible] def cartanReesPolynomial : Algebra (Polynomial K) (CartanRees d) :=
  (Polynomial.aeval (cartanReesParameter d)).toRingHom.toAlgebra

attribute [local instance] cartanReesPolynomial

theorem cartanReesTower : IsScalarTower K (Polynomial K) (CartanRees d) :=
  IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C (cartanReesParameter d) c).symm

theorem cartanReesPolynomial_X :
    algebraMap (Polynomial K) (CartanRees d) Polynomial.X = cartanReesParameter d :=
  Polynomial.aeval_X _

theorem cartanRees_X_pow_val (n : ℕ) :
    (algebraMap (Polynomial K) (CartanRees d) (Polynomial.X ^ n)).val =
      single (n : ℤ) (1 : d.Cartan) := by
  rw [map_pow, cartanReesPolynomial_X]
  change (single (1 : ℤ) (1 : d.Cartan)) ^ n = _
  rw [single_pow, nsmul_eq_mul, mul_one, one_pow]

theorem cartanRees_monomial_coeff (n : ℕ) (c : K) (x : CartanRees d) (j : ℤ) (l : d.Λ) :
    (((Polynomial.monomial n c : Polynomial K) • x).val.coeff j).val.coeff l =
      c • (x.val.coeff (j - n)).val.coeff l := by
  have hsm : (Polynomial.monomial n c : Polynomial K) • x =
      c • ((Polynomial.X ^ n : Polynomial K) • x) := by
    let := cartanReesTower d
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← algebraMap_smul (Polynomial K) c,
      Polynomial.algebraMap_eq]
  rw [hsm, CartanRees.val_smul, coeff_smul, Finsupp.smul_apply, Subalgebra.coe_smul,
    coeff_smul, Finsupp.smul_apply]
  congr 1
  rw [Algebra.smul_def, CartanRees.val_mul, cartanRees_X_pow_val]
  have hc : (single (n : ℤ) (1 : d.Cartan) * x.val).coeff j = x.val.coeff (j - n) :=
    (congrArg (single (n : ℤ) (1 : d.Cartan) * x.val).coeff (by omega : j = n + (j - n))).trans
      ((coeff_single_mul_add x.val 1 n (j - n)).trans (one_mul _))
  rw [hc]

/-- The `m`-th height-homogeneous piece of `CartanRees d`: every `t^j`-coefficient
lies in `d.cartanPiece d.height m`. -/
def cartanReesHeightPiece (m : ℤ) : Submodule K (CartanRees d) where
  carrier := {f | ∀ j : ℤ, f.val.coeff j ∈ d.cartanPiece d.height m}
  zero_mem' _ _ _ := by
    rw [CartanRees.val_zero]
    simp
  add_mem' {x y} hx hy j i hi := by
    change ((x + y).val.coeff j).val.coeff i = 0
    rw [CartanRees.val_add, coeff_add, Finsupp.add_apply, Subalgebra.coe_add, coeff_add,
      Finsupp.add_apply, hx j i hi, hy j i hi, add_zero]
  smul_mem' c x hx j i hi := by
    change ((c • x).val.coeff j).val.coeff i = 0
    rw [CartanRees.val_smul, coeff_smul, Finsupp.smul_apply, Subalgebra.coe_smul, coeff_smul,
      Finsupp.smul_apply, hx j i hi, smul_zero]

theorem mem_cartanReesHeightPiece (m : ℤ) (f : CartanRees d) :
    f ∈ cartanReesHeightPiece d m ↔
      ∀ (j : ℤ) (i : d.Λ), d.height i.val ≠ m → (f.val.coeff j).val.coeff i = 0 := Iff.rfl

/-- Generator embedding `∇(λ) → CartanRees d`, `s ↦ s · t^{-d(λ)}`. -/
def cartanReesTerm (i : d.Λ) : d.cartanFamily.space i →ₗ[K] CartanRees d where
  toFun s :=
    ⟨single (-d.degree i.val) (d.cartanFamily.incl i s), fun j l h => by
      change laurentCartanCoeff d j l (single (-d.degree i.val) (d.cartanFamily.incl i s)) ≠ 0 at h
      rw [laurentCartanCoeff_single] at h
      by_cases hj : j = -d.degree i.val
      · subst j
        rw [ite_eq_left rfl] at h
        by_cases hl : l = i
        · subst l; exact le_rfl
        · exact (h ((cartanCoeff_incl d i l s).trans (ite_eq_right hl))).elim
      · exact (h (ite_eq_right hj)).elim⟩
  map_add' x y := CartanRees.ext (by
    change single _ (d.cartanFamily.incl i (x + y)) =
      single _ (d.cartanFamily.incl i x) + single _ (d.cartanFamily.incl i y)
    rw [map_add, single_add])
  map_smul' c x := CartanRees.ext (by
    change single _ (d.cartanFamily.incl i (c • x)) =
      c • single _ (d.cartanFamily.incl i x)
    rw [map_smul, smul_single])

theorem cartanReesTerm_val (i : d.Λ) (s : d.cartanFamily.space i) :
    (cartanReesTerm d i s).val = single (-d.degree i.val) (d.cartanFamily.incl i s) := rfl

theorem cartanReesTerm_coeff (i : d.Λ) (s : d.cartanFamily.space i) (j : ℤ) (l : d.Λ) :
    cartanReesCoeff d j l (cartanReesTerm d i s) =
      if j = -d.degree i.val then (if l = i then s.val else 0) else 0 := by
  change laurentCartanCoeff d j l (single (-d.degree i.val) (d.cartanFamily.incl i s)) = _
  rw [laurentCartanCoeff_single]
  by_cases hj : j = -d.degree i.val
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact cartanCoeff_incl d i l s
  · rw [ite_eq_right hj, ite_eq_right hj]

theorem cartanReesTerm_one : cartanReesTerm d 0 ⟨1, d.cartanFamily.one⟩ = 1 := by
  apply CartanRees.ext
  change single (-d.degree (0 : d.Λ).val) (d.cartanFamily.incl 0 ⟨1, d.cartanFamily.one⟩) = 1
  rw [AddSubmonoid.coe_zero, d.degree_zero, neg_zero, d.cartanFamily.incl_unit, ← one_def]

theorem cartanReesTerm_mul {i j : d.Λ} (s : d.cartanFamily.space i) (r : d.cartanFamily.space j) :
    cartanReesTerm d i s * cartanReesTerm d j r =
      cartanReesTerm d (i + j) ⟨s.val * r.val, d.cartanFamily.mul s.property r.property⟩ := by
  apply CartanRees.ext
  change single (-d.degree i.val) (d.cartanFamily.incl i s) *
      single (-d.degree j.val) (d.cartanFamily.incl j r) =
    single (-d.degree (i + j).val) (d.cartanFamily.incl (i + j)
      ⟨s.val * r.val, d.cartanFamily.mul s.property r.property⟩)
  rw [single_mul_single, d.cartanFamily.incl_mul, AddSubmonoid.coe_add, d.degree_add, neg_add]

theorem cartanReesTerm_height (i : d.Λ) (s : d.cartanFamily.space i) :
    cartanReesTerm d i s ∈ cartanReesHeightPiece d (d.height i.val) := by
  intro j l hl
  change cartanReesCoeff d j l (cartanReesTerm d i s) = 0
  rw [cartanReesTerm_coeff]
  split
  · exact ite_eq_right fun h => hl (congrArg (fun a : d.Λ => d.height a.val) h)
  · rfl

theorem cartanRees_X_pow_smul_term (n : ℕ) (i : d.Λ) (s : d.cartanFamily.space i) :
    ((Polynomial.X ^ n : Polynomial K) • cartanReesTerm d i s).val =
      single ((n : ℤ) - d.degree i.val) (d.cartanFamily.incl i s) := by
  rw [Algebra.smul_def, CartanRees.val_mul, cartanRees_X_pow_val, cartanReesTerm_val,
    single_mul_single, one_mul, sub_eq_add_neg]

theorem cartanRees_X_pow_smul_term_coeff (n : ℕ) (i : d.Λ) (s : d.cartanFamily.space i)
    (j : ℤ) (l : d.Λ) :
    cartanReesCoeff d j l ((Polynomial.X ^ n : Polynomial K) • cartanReesTerm d i s) =
      if j = (n : ℤ) - d.degree i.val then (if l = i then s.val else 0) else 0 := by
  change laurentCartanCoeff d j l
      (((Polynomial.X ^ n : Polynomial K) • cartanReesTerm d i s).val) = _
  rw [cartanRees_X_pow_smul_term, laurentCartanCoeff_single]
  by_cases hj : j = (n : ℤ) - d.degree i.val
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact cartanCoeff_incl d i l s
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- The `λ`-th `K[t]`-summand `∇(λ) · t^{-d(λ)} · K[t]` inside `CartanRees d`. -/
def cartanReesSummand (i : d.Λ) : Submodule (Polynomial K) (CartanRees d) :=
  Submodule.span (Polynomial K) (Set.range (cartanReesTerm d i))

theorem mem_cartanReesSummand_iff (i : d.Λ) (f : CartanRees d) :
    f ∈ cartanReesSummand d i ↔
      ∀ (j : ℤ) (l : d.Λ), l ≠ i → (f.val.coeff j).val.coeff l = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun g _ =>
        ∀ (j : ℤ) (l : d.Λ), l ≠ i → (g.val.coeff j).val.coeff l = 0)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨s, rfl⟩ j l hli
      change cartanReesCoeff d j l (cartanReesTerm d i s) = 0
      rw [cartanReesTerm_coeff]
      by_cases hj : j = -d.degree i.val
      · rw [ite_eq_left hj, ite_eq_right hli]
      · rw [ite_eq_right hj]
    · intro j l _; rw [CartanRees.val_zero]; simp
    · intro x y _ _ hx hy j l hli
      change cartanReesCoeff d j l (x + y) = 0
      rw [map_add, cartanReesCoeff_apply, cartanReesCoeff_apply, hx j l hli, hy j l hli, add_zero]
    · intro p x _ hx j l hli
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [add_smul]
        change cartanReesCoeff d j l (p • x + q • x) = 0
        rw [map_add, cartanReesCoeff_apply, cartanReesCoeff_apply, hp, hq, add_zero]
      | monomial n c =>
        rw [cartanRees_monomial_coeff, hx (j - n) l hli, smul_zero]
  · intro hf
    have heq : f = ∑ j ∈ f.val.coeff.support,
        (Polynomial.X ^ (j + d.degree i.val).toNat : Polynomial K) •
          cartanReesTerm d i (d.cartanFamily.component i (f.val.coeff j)) := by
      apply cartanRees_ext
      intro k l
      change cartanReesCoeff d k l f = cartanReesCoeff d k l _
      rw [map_sum]
      by_cases hli : l = i
      · subst l
        by_cases hk : k ∈ f.val.coeff.support
        · rw [Finset.sum_eq_single_of_mem k hk]
          · rw [cartanRees_X_pow_smul_term_coeff]
            by_cases hnz : (f.val.coeff k).val.coeff i = 0
            · change (f.val.coeff k).val.coeff i = _
              rw [hnz]
              split
              · rw [ite_eq_left rfl]; exact hnz.symm
              · rfl
            · have hle := f.property k i hnz
              rw [show ((k + d.degree i.val).toNat : ℤ) - d.degree i.val = k by omega,
                ite_eq_left rfl, ite_eq_left rfl]
              rfl
          · intro j _ hjk
            rw [cartanRees_X_pow_smul_term_coeff]
            by_cases hnz : (f.val.coeff j).val.coeff i = 0
            · split
              · rw [ite_eq_left rfl]; exact hnz
              · rfl
            · have hle := f.property j i hnz
              rw [show ((j + d.degree i.val).toNat : ℤ) - d.degree i.val = j by omega,
                ite_eq_right (Ne.symm hjk)]
        · rw [cartanReesCoeff_apply, Finsupp.notMem_support_iff.mp hk]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [cartanRees_X_pow_smul_term_coeff]
          by_cases hnz : (f.val.coeff j).val.coeff i = 0
          · split
            · rw [ite_eq_left rfl]; exact hnz
            · rfl
          · have hle := f.property j i hnz
            have hne : k ≠ j := fun he => hk (he ▸ hj)
            rw [show ((j + d.degree i.val).toNat : ℤ) - d.degree i.val = j by omega,
              ite_eq_right hne]
      · rw [cartanReesCoeff_apply, hf k l hli]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [cartanRees_X_pow_smul_term_coeff]
        by_cases hk : k = ((j + d.degree i.val).toNat : ℤ) - d.degree i.val
        · rw [ite_eq_left hk, ite_eq_right hli]
        · rw [ite_eq_right hk]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- `CartanRees d` is the internal `K[t]`-module direct sum
`⨁_{λ ∈ d.Λ} ∇(λ) · t^{-d(λ)} · K[t]` (`family.tex` lines 156–157). -/
theorem cartanRees_isInternal :
    DirectSum.IsInternal (cartanReesSummand d) := by
  have hcoeff (x : ⨁ i : d.Λ, cartanReesSummand d i) (j : ℤ) (i : d.Λ) :
      cartanReesCoeff d j i (DirectSum.coeAddMonoidHom (cartanReesSummand d) x) =
        cartanReesCoeff d j i (x i).val := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hki : k = i
      · subst hki
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne (β := fun l => cartanReesSummand d l) k i y (Ne.symm hki)]
        change cartanReesCoeff d j i y.val = cartanReesCoeff d j i 0
        rw [map_zero]
        exact (mem_cartanReesSummand_iff d k y.val).mp y.property j i (Ne.symm hki)
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, DirectSum.add_apply, Submodule.coe_add, map_add]
  constructor
  · intro x y hxy
    apply DirectSum.ext
    intro i
    apply Subtype.ext
    apply cartanRees_ext
    intro j l
    by_cases hli : l = i
    · subst l
      change cartanReesCoeff d j i (x i).val = cartanReesCoeff d j i (y i).val
      rw [← hcoeff x j i, ← hcoeff y j i, hxy]
    · exact ((mem_cartanReesSummand_iff d i (x i).val).mp (x i).property j l hli).trans
        ((mem_cartanReesSummand_iff d i (y i).val).mp (y i).property j l hli).symm
  · intro f
    let S : Finset d.Λ := f.val.coeff.support.biUnion fun j => (f.val.coeff j).val.coeff.support
    let part (i : d.Λ) : CartanRees d :=
      ⟨∑ j ∈ f.val.coeff.support,
          single j (d.cartanFamily.incl i (d.cartanFamily.component i (f.val.coeff j))),
        fun j l h => by
          change laurentCartanCoeff d j l _ ≠ 0 at h
          rw [map_sum] at h
          obtain ⟨k, _, hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          rw [laurentCartanCoeff_single] at hkn
          by_cases hjk : j = k
          · subst j
            rw [ite_eq_left rfl] at hkn
            change cartanCoeff d l (d.cartanFamily.incl i _) ≠ 0 at hkn
            rw [cartanCoeff_incl] at hkn
            by_cases hli : l = i
            · subst l
              rw [ite_eq_left rfl] at hkn
              exact f.property k i hkn
            · exact (hkn (ite_eq_right hli)).elim
          · exact (hkn (ite_eq_right hjk)).elim⟩
    have hpart_coeff (i : d.Λ) (j : ℤ) (l : d.Λ) :
        cartanReesCoeff d j l (part i) = if l = i then (f.val.coeff j).val.coeff i else 0 := by
      change laurentCartanCoeff d j l
          (∑ k ∈ f.val.coeff.support,
            single k (d.cartanFamily.incl i (d.cartanFamily.component i (f.val.coeff k)))) = _
      rw [map_sum]
      by_cases hj : j ∈ f.val.coeff.support
      · rw [Finset.sum_eq_single_of_mem j hj]
        · rw [laurentCartanCoeff_single, ite_eq_left rfl]
          exact cartanCoeff_incl d i l (d.cartanFamily.component i (f.val.coeff j))
        · intro k _ hkj
          rw [laurentCartanCoeff_single, ite_eq_right (Ne.symm hkj)]
      · rw [Finsupp.notMem_support_iff.mp hj]
        have hz : (0 : d.Cartan).val.coeff i = 0 := by simp
        rw [hz, ite_self]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [laurentCartanCoeff_single, ite_eq_right (fun (he : j = k) => hj (he ▸ hk))]
    have hpart_mem (i : d.Λ) : part i ∈ cartanReesSummand d i := by
      rw [mem_cartanReesSummand_iff]
      intro j l hli
      change cartanReesCoeff d j l (part i) = 0
      rw [hpart_coeff, ite_eq_right hli]
    refine ⟨∑ i ∈ S, DirectSum.of (fun k => cartanReesSummand d k) i ⟨part i, hpart_mem i⟩, ?_⟩
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    apply cartanRees_ext
    intro j l
    change cartanReesCoeff d j l _ = cartanReesCoeff d j l f
    rw [map_sum]
    by_cases hlS : l ∈ S
    · rw [Finset.sum_eq_single_of_mem l hlS]
      · rw [hpart_coeff, ite_eq_left rfl]; rfl
      · intro i _ hil
        rw [hpart_coeff, ite_eq_right (Ne.symm hil)]
    · have hz : (f.val.coeff j).val.coeff l = 0 := by
        by_contra hne
        have hj : j ∈ f.val.coeff.support := Finsupp.mem_support_iff.mpr fun h => by
          rw [h] at hne; exact hne (by simp)
        exact hlS (Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.mem_support_iff.mpr hne⟩)
      rw [cartanReesCoeff_apply, hz]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hpart_coeff, ite_eq_right (fun (he : l = i) => hlS (he ▸ hi))]

end CartanRees

end
end CharTwo.FamilyFields
