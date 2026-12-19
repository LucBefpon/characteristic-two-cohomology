import CharTwo.HeightRows

/-! # Multiplicativity of highest coefficients in the associated graded algebra -/
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K]
  (d : F.Data) (X : G.AlgebraAction B)

/-- Evaluate every section at the same group element. -/
def atPoint (g : G.Point K) : d.Cartan →ₐ[K] AddMonoidAlgebra K d.Λ :=
  (mapAlgHom d.Λ (Pi.evalAlgHom K (fun _ => K) g)).comp d.cartanFamily.sums.val

theorem atPoint_coeff (g : G.Point K) (a : d.Cartan) (i : d.Λ) :
    (d.atPoint g a).coeff i = a.val.coeff i g := by
  unfold atPoint
  rw [AlgHom.comp_apply, coeff_mapAlgHom]
  rfl

theorem cartan_ext {a b : d.Cartan} (h : ∀ i, a.val.coeff i = b.val.coeff i) : a = b :=
  Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h))

theorem atPoint_ext {a b : d.Cartan} (h : ∀ g, d.atPoint g a = d.atPoint g b) : a = b := by
  apply d.cartan_ext
  intro i
  funext g
  rw [← d.atPoint_coeff, ← d.atPoint_coeff, h]

def Wprod {m n : ℤ} (x : d.W X.rep m) (y : d.W X.rep n) : d.W X.rep (m+n) :=
  ⟨x.val*y.val,d.W_mul X x.property y.property⟩

theorem Wprod_val {m n : ℤ} (x : d.W X.rep m) (y : d.W X.rep n) :
    (d.Wprod X x y).val = x.val * y.val := rfl

/-- Decompose inside a single step, retaining the bound on all translates. -/
@[elab_as_elim] theorem W_induction {m : ℤ} {P : d.W X.rep m → Prop} (x : d.W X.rep m)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (weight : ∀ i (x : d.W X.rep m), x.val ∈ d.weight X.rep i → x.val ≠ 0 → P x) : P x := by
  let s := d.split X.rep
  let v (i : F.P) : d.W X.rep m := ⟨s.proj i x.val, d.proj_W X x.property i⟩
  have he : ∑ i ∈ s.support x.val, v i = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact s.sum_proj x.val
  rw [← he]
  apply Finset.sum_induction _ _ add zero
  intro i _
  by_cases hn : (v i).val = 0
  · rw [show v i = 0 from Subtype.ext hn]
    exact zero
  exact weight i (v i) (s.weight_proj _ _) hn

theorem weight_one : (1 : B) ∈ d.weight X.rep 0 := by
  apply (d.eig_iff X.rep).mpr
  intro t
  rw [X.act_rep, map_one, Lattice.character_zero, Units.val_one, one_smul]

namespace Peaks
variable {d X} {e : B →ₐ[K] K} (p : d.Peaks X e)
include p

def sample (p : d.Peaks X e) (m : ℤ) : d.W X.rep m →ₗ[K] AddMonoidAlgebra K d.Λ :=
  (d.atPoint 1).toLinearMap.comp (p.top m)

theorem sample_coeff {m : ℤ} (x : d.W X.rep m) (i : d.Λ) :
    (p.sample m x).coeff i =
      if d.height i.val = m then e ((d.split X.rep).proj i.val x.val) else 0 := by
  change (d.atPoint 1 (p.top m x)).coeff i = _
  rw [d.atPoint_coeff, p.top_coeff]
  split
  · rw [matrix_apply, inv_one, X.act_one, AlgHom.id_apply]
  · rfl

theorem sample_act {m : ℤ} (x : d.W X.rep m) (g : G.Point K) :
    d.atPoint g (p.top m x) = p.sample m ⟨X.act g⁻¹ x.val,d.W_act X x.property g⁻¹⟩ := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [d.atPoint_coeff, p.top_coeff, p.sample_coeff]
  split
  · exact d.matrix_apply X e _ _ _
  · rfl

theorem sample_single {m : ℤ} (x : d.W X.rep m) (i : d.Λ)
    (hx : x.val ∈ d.weight X.rep i.val) (hi : d.height i.val = m) :
    p.sample m x = single i (e x.val) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [p.sample_coeff, coeff_single]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left hi, (d.split X.rep).proj_same hx, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne he, (d.split X.rep).proj_other (fun h => he (Subtype.ext h)) hx,
      map_zero, ite_self]

theorem sample_lower {m : ℤ} (x : d.W X.rep m) (i : F.P)
    (hx : x.val ∈ d.weight X.rep i) (hi : d.height i < m) :
    p.sample m x = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [p.sample_coeff]
  split
  · next hj =>
    rw [(d.split X.rep).proj_other (show j.val ≠ i from fun h => hi.ne (h ▸ hj)) hx, map_zero]
    rfl
  · rfl

theorem weight_allowed {m : ℤ} (x : d.W X.rep m) (i : F.P)
    (hx : x.val ∈ d.weight X.rep i) (hn : x.val ≠ 0) (hi : d.height i = m) : i ∈ d.Λ :=
  (p.proj_test x.property hi (by rw [(d.split X.rep).proj_same hx]; exact hn)).2

theorem sample_mul_weight {m n : ℤ} (x : d.W X.rep m) (y : d.W X.rep n) (i j : F.P)
    (hi : x.val ∈ d.weight X.rep i) (hx : x.val ≠ 0)
    (hj : y.val ∈ d.weight X.rep j) (hy : y.val ≠ 0) :
    p.sample (m+n) (d.Wprod X x y) = p.sample m x * p.sample n y := by
  have hxy : (d.Wprod X x y).val ∈ d.weight X.rep (i+j) := d.weight_mul X hi hj
  have hle := d.W_weight X.rep x.property hi hx
  have hle' := d.W_weight X.rep y.property hj hy
  rcases hle.lt_or_eq with h | h
  · rw [p.sample_lower x i hi h, zero_mul, p.sample_lower _ _ hxy (by rw [height_add]; omega)]
  rcases hle'.lt_or_eq with k | k
  · rw [p.sample_lower y j hj k, mul_zero, p.sample_lower _ _ hxy (by rw [height_add]; omega)]
  let a : d.Λ := ⟨i,p.weight_allowed x i hi hx h⟩
  let b : d.Λ := ⟨j,p.weight_allowed y j hj hy k⟩
  have he : d.height (a+b).val = m+n := (d.height_add i j).trans (congrArg₂ (·+·) h k)
  rw [p.sample_single x a hi h, p.sample_single y b hj k, single_mul_single,
    p.sample_single _ (a+b) hxy he, Wprod_val, map_mul]

theorem sample_mul {m n : ℤ} (x : d.W X.rep m) (y : d.W X.rep n) :
    p.sample (m+n) (d.Wprod X x y) = p.sample m x * p.sample n y := by
  induction x using d.W_induction X with
  | zero =>
    rw [show d.Wprod X (0 : d.W X.rep m) y = 0 from Subtype.ext (zero_mul _),
      map_zero, map_zero, zero_mul]
  | add x z hx hz =>
    rw [show d.Wprod X (x+z) y = d.Wprod X x y + d.Wprod X z y from Subtype.ext (add_mul _ _ _),
      map_add, map_add, hx, hz, add_mul]
  | weight i x hi hx =>
    induction y using d.W_induction X with
    | zero =>
      rw [show d.Wprod X x (0 : d.W X.rep n) = 0 from Subtype.ext (mul_zero _),
        map_zero, map_zero, mul_zero]
    | add y z hy hz =>
      rw [show d.Wprod X x (y+z) = d.Wprod X x y + d.Wprod X x z from Subtype.ext (mul_add _ _ _),
        map_add, map_add, hy, hz, mul_add]
    | weight j y hj hy => exact p.sample_mul_weight x y i j hi hx hj hy

theorem top_mul (m n : ℤ) (x : d.W X.rep m) (y : d.W X.rep n) :
    p.top (m+n) (d.Wprod X x y) = p.top m x * p.top n y := by
  apply d.atPoint_ext
  intro g
  rw [map_mul, p.sample_act, p.sample_act, p.sample_act, ← p.sample_mul]
  exact congrArg (p.sample (m+n)) (Subtype.ext (map_mul _ _ _))

theorem top_one : p.top 0 ⟨1,d.W_one X⟩ = 1 := by
  apply d.atPoint_ext
  intro g
  rw [map_one, p.sample_act]
  have h : (⟨X.act g⁻¹ 1,d.W_act X (d.W_one X) g⁻¹⟩ : d.W X.rep 0) = ⟨1,d.W_one X⟩ :=
    Subtype.ext (map_one _)
  rw [h, p.sample_single _ 0 (d.weight_one X) d.height_zero]
  change single _ (e 1) = _
  rw [map_one, one_def]

/-- The algebra map to the Cartan algebra, before using any dimension equality. -/
def hull (p : d.Peaks X e) : d.GrW X →ₐ[K] d.Cartan :=
  (d.heightFiltration X).descend p.top p.top_one p.top_mul p.top_prev

theorem hull_term (m : ℤ) (x : d.W X.rep m) :
    p.hull ((d.heightFiltration X).term m x) = p.top m x :=
  (d.heightFiltration X).descend_term _ _ _ _ _ _

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
