import CharTwo.SymbolFiltration
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The associated graded of a decreasing multiplicative ideal filtration

We realize the direct sum of the groups `W q / W (q+1)` as polynomials
whose degree-q coefficient is in `W q`, modulo polynomials whose degree-q
coefficient is in `W (q+1)`. The multiplication is ordinary convolution.
`term_eq_iff`, `gr_induction`, and `proj_term` give the quotient relation,
finite sums of homogeneous elements, and the
canonical homogeneous projections.
-/

namespace CharTwo.Symbol
open Polynomial
set_option autoImplicit false
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]

section Graded
variable (W : ℕ → Ideal A) [Filtration W]

/-- The nonnegatively graded Rees subring for `W`. -/
def rees : Subring (Polynomial A) where
  carrier := {p | ∀ n, p.coeff n ∈ W n}
  zero_mem' := fun n => by simp
  one_mem' := by
    intro n
    change (1 : Polynomial A).coeff n ∈ W n
    by_cases h : n = 0
    · subst n
      exact mem_zero W _
    · simp [coeff_one, h]
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add]
    exact (W n).add_mem (hp n) (hq n)
  neg_mem' := by
    intro p hp n
    rw [coeff_neg]
    exact (W n).neg_mem (hp n)
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul]
    apply sum_mem
    intro i hi
    rw [← Finset.mem_antidiagonal.mp hi]
    exact mul_mem (hp _) (hq _)

theorem coeff_mem (p : rees W) (n : ℕ) : p.val.coeff n ∈ W n := p.property n

/-- The shifted Rees ideal, with one higher order imposed at every index. -/
def shift : Ideal (rees W) where
  carrier := {p | ∀ n, p.val.coeff n ∈ W (n + 1)}
  zero_mem' := by
    intro n
    change (0 : Polynomial A).coeff n ∈ _
    simp
  add_mem' := by
    intro p q hp hq n
    change (p.val + q.val).coeff n ∈ _
    rw [coeff_add]
    exact (W (n+1)).add_mem (hp n) (hq n)
  smul_mem' := by
    intro p q hq n
    change (p.val * q.val).coeff n ∈ _
    rw [coeff_mul]
    apply sum_mem
    intro i hi
    rw [← Finset.mem_antidiagonal.mp hi, Nat.add_assoc]
    exact mul_mem (coeff_mem W p _) (hq _)

/-- Associated graded ring of `W`. -/
abbrev Gr := ↥(rees W) ⧸ shift W

abbrev grMk : rees W →+* Gr W := Ideal.Quotient.mk (shift W)

theorem grMk_surjective : Function.Surjective (grMk W) :=
  Ideal.Quotient.mk_surjective

theorem grMk_eq_zero_iff (p : rees W) :
    grMk W p = 0 ↔ ∀ n, p.val.coeff n ∈ W (n + 1) :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Homogeneous elements before taking the quotient. -/
def mono (n : ℕ) (a : A) (ha : a ∈ W n) : rees W :=
  ⟨monomial n a, by
    intro j
    by_cases h : j = n
    · subst j
      rwa [coeff_monomial_same]
    · rw [coeff_monomial_of_ne _ h]
      exact (W j).zero_mem⟩

/-- The element of grade `n` represented by `a`. -/
def term (n : ℕ) (a : A) (ha : a ∈ W n) : Gr W := grMk W (mono W n a ha)

@[simp] theorem term_zero (n : ℕ) (h : (0 : A) ∈ W n) : term W n 0 h = 0 := by
  have hm : mono W n 0 h = 0 := Subtype.ext (monomial_zero_right n)
  rw [term, hm, map_zero]

@[simp] theorem term_one (h : (1 : A) ∈ W 0) : term W 0 1 h = 1 := by
  have hm : mono W 0 1 h = 1 := Subtype.ext (by
    change monomial 0 (1 : A) = 1
    rw [monomial_zero_left, C_1])
  rw [term, hm, map_one]

theorem term_add {n : ℕ} {a b : A} (ha : a ∈ W n) (hb : b ∈ W n) :
    term W n a ha + term W n b hb = term W n (a + b) ((W n).add_mem ha hb) := by
  unfold term
  rw [← map_add]
  exact congrArg (grMk W) (Subtype.ext (map_add (monomial n) a b).symm)

theorem term_sub {n : ℕ} {a b : A} (ha : a ∈ W n) (hb : b ∈ W n) :
    term W n a ha - term W n b hb = term W n (a - b) ((W n).sub_mem ha hb) := by
  unfold term
  rw [← map_sub]
  exact congrArg (grMk W) (Subtype.ext (map_sub (monomial n) a b).symm)

theorem term_mul {n m : ℕ} {a b : A} (ha : a ∈ W n) (hb : b ∈ W m) :
    term W n a ha * term W m b hb = term W (n+m) (a*b) (mul_mem ha hb) := by
  unfold term
  rw [← map_mul]
  exact congrArg (grMk W) (Subtype.ext (monomial_mul_monomial n m a b))

theorem term_eq_zero_iff {n : ℕ} {a : A} (ha : a ∈ W n) :
    term W n a ha = 0 ↔ a ∈ W (n+1) := by
  rw [term, grMk_eq_zero_iff]
  change (∀ j, (monomial n a).coeff j ∈ W (j + 1)) ↔ _
  constructor
  · intro h
    simpa only [coeff_monomial_same] using h n
  · intro h j
    by_cases hj : j = n
    · subst j
      rwa [coeff_monomial_same]
    · rw [coeff_monomial_of_ne _ hj]
      exact (W _).zero_mem

theorem term_eq_iff {n : ℕ} {a b : A} (ha : a ∈ W n) (hb : b ∈ W n) :
    term W n a ha = term W n b hb ↔ a - b ∈ W (n+1) := by
  rw [← sub_eq_zero, term_sub, term_eq_zero_iff]

theorem term_congr {n : ℕ} {a b : A} {ha : a ∈ W n} {hb : b ∈ W n} (e : a = b) :
    term W n a ha = term W n b hb := by subst b; rfl

theorem sum_mono (p : rees W) :
    ∑ n ∈ p.val.support, mono W n (p.val.coeff n) (coeff_mem W p n) = p := by
  apply Subtype.ext
  change (rees W).subtype _ = (rees W).subtype _
  rw [map_sum]
  exact (sum_def p.val (fun n a => monomial n a)).symm.trans (sum_monomial_eq p.val)

theorem sum_term (p : rees W) :
    ∑ n ∈ p.val.support, term W n (p.val.coeff n) (coeff_mem W p n) = grMk W p := by
  unfold term
  rw [← map_sum, sum_mono]

/-- Every element has finite homogeneous support. -/
@[elab_as_elim]
theorem gr_induction {P : Gr W → Prop} (x : Gr W) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (hom : ∀ n a ha, P (term W n a ha)) : P x := by
  obtain ⟨p, rfl⟩ := grMk_surjective W x
  rw [← sum_term W p]
  exact Finset.sum_induction _ P add zero (fun _ _ => hom _ _ _)

/-- An additive map out of the Rees subring killing the shifted ideal descends. -/
def descend {M : Type*} [AddCommGroup M] (f : rees W →+ M)
    (hf : ∀ p ∈ shift W, f p = 0) : Gr W →+ M :=
  AddMonoidHom.liftOfSurjective (grMk W).toAddMonoidHom (grMk_surjective W)
    ⟨f, fun p hp => AddMonoidHom.mem_ker.mpr (hf p ((grMk_eq_zero_iff W p).mp hp))⟩

theorem descend_grMk {M : Type*} [AddCommGroup M] (f : rees W →+ M)
    (hf : ∀ p ∈ shift W, f p = 0) (p : rees W) :
    descend W f hf (grMk W p) = f p := by
  let e := AddMonoidHom.liftOfSurjective (G₃ := M) (grMk W).toAddMonoidHom
    (grMk_surjective W)
  let g : {g : rees W →+ M // (grMk W).toAddMonoidHom.ker ≤ g.ker} :=
    ⟨f, fun a ha => AddMonoidHom.mem_ker.mpr (hf a ((grMk_eq_zero_iff W a).mp ha))⟩
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply g)) p

/-- Projection to a homogeneous component on representatives. -/
def projRees (q : ℕ) : rees W →+ Gr W where
  toFun p := term W q (p.val.coeff q) (coeff_mem W p q)
  map_zero' := term_zero W q _
  map_add' p r := by
    rw [term_add]
    exact term_congr W (coeff_add _ _ _)

/-- Projection to the component of degree `q`. -/
def proj (q : ℕ) : Gr W →+ Gr W :=
  descend W (projRees W q) fun _ hp => (term_eq_zero_iff W _).mpr (hp q)

theorem proj_grMk (q : ℕ) (p : rees W) :
    proj W q (grMk W p) = term W q (p.val.coeff q) (coeff_mem W p q) :=
  descend_grMk W (projRees W q) _ p

theorem proj_term (q n : ℕ) (a : A) (ha : a ∈ W n) :
    proj W q (term W n a ha) = if q = n then term W n a ha else 0 := by
  rw [term, proj_grMk]
  by_cases h : q = n
  · subst q
    rw [ite_eq_left rfl]
    exact term_congr W (coeff_monomial_same n a)
  · rw [ite_eq_right h, term_eq_zero_iff]
    change (monomial n a).coeff q ∈ _
    rw [coeff_monomial_of_ne _ h]
    exact (W _).zero_mem

theorem gr_ext_zero {x : Gr W} (h : ∀ q, proj W q x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := grMk_surjective W x
  apply (grMk_eq_zero_iff W _).mpr
  intro q
  have hq := h q
  rwa [proj_grMk, term_eq_zero_iff] at hq

theorem gr_ext {x y : Gr W} (h : ∀ q, proj W q x = proj W q y) : x = y := by
  apply sub_eq_zero.mp
  apply gr_ext_zero W
  intro q
  rw [map_sub, h, sub_self]

/-- The additive subgroup of terms of a specified degree. -/
def homogeneous (q : ℕ) : AddSubgroup (Gr W) := (proj W q).range

theorem mem_homogeneous {q : ℕ} {x : Gr W} :
    x ∈ homogeneous W q ↔ ∃ a ha, term W q a ha = x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := grMk_surjective W y
    exact ⟨_, _, (proj_grMk W q p).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (proj_term W q q a ha).trans (ite_eq_left rfl)⟩

end Graded

section Maps
variable {W : ℕ → Ideal A} [Filtration W] {V : ℕ → Ideal B} [Filtration V]

/-- The map of Rees rings induced by a filtered homomorphism. -/
def mapRees (f : A →+* B) (hf : ∀ n x, x ∈ W n → f x ∈ V n) : rees W →+* rees V :=
  ((mapRingHom f).comp (rees W).subtype).codRestrict _ fun p n => by
    change (p.val.map f).coeff n ∈ V n
    rw [coeff_map]
    exact hf n _ (coeff_mem W p n)

/-- The induced map of associated graded rings. -/
def mapGr (f : A →+* B) (hf : ∀ n x, x ∈ W n → f x ∈ V n) : Gr W →+* Gr V :=
  Ideal.Quotient.lift (shift W) ((grMk V).comp (mapRees f hf)) (by
    intro p hp
    apply (grMk_eq_zero_iff V _).mpr
    intro n
    change (p.val.map f).coeff n ∈ _
    rw [coeff_map]
    exact hf _ _ (hp n))

theorem mapGr_term (f : A →+* B) (hf : ∀ n x, x ∈ W n → f x ∈ V n)
    {n : ℕ} {x : A} (hx : x ∈ W n) :
    mapGr f hf (term W n x hx) = term V n (f x) (hf n x hx) := by
  change grMk V (mapRees f hf (mono W n x hx)) = _
  exact congrArg (grMk V) (Subtype.ext (map_monomial f))

end Maps
end
end CharTwo.Symbol
