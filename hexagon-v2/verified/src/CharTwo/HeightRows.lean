import CharTwo.CartanAlgebra
import CharTwo.CascadeLattice
import CharTwo.IndexedLift

/-!
# Height quotients as rows of induced modules

A single evaluation detecting nonzero highest vectors defines the maps
on every height. Regularity is proved for the actual rational action on
the algebra. All rows are on the given group, including central quotients.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K]
  (d : F.Data) (X : G.AlgebraAction B) (e : B →ₐ[K] K)

/-- Conditions of the height argument before any dimension comparison. -/
structure Peaks : Prop where
  expansion : d.Expansion
  up : (d.split X.rep).Raises
  down : (d.split X.rep).Lowers
  test : ∀ (i : F.P) (x : B), x ≠ 0 → d.weights.Highest (Representation.onPoints X.rep) i x →
    e x ≠ 0 ∧ i ∈ d.Λ

abbrev matrix (i : F.P) :=
  (d.split X.rep).matrix e.toLinearMap i

theorem matrix_apply (i : F.P) (x : B) (g : G.Point K) :
    d.matrix X e i x g = e ((d.split X.rep).proj i (X.act g⁻¹ x)) := by
  rw [← X.act_rep]
  rfl

theorem matrix_act (i : F.P) (x : B) (g y : G.Point K) :
    d.matrix X e i (X.act g x) y = d.matrix X e i x (g⁻¹*y) := by
  rw [matrix_apply, matrix_apply, mul_inv_rev, inv_inv, X.act_mul, AlgHom.comp_apply]

theorem matrix_regular (i : F.P) (x : B) :
    d.matrix X e i x ∈ G.regular.toLinearMap.range := by
  let f := e.toLinearMap.comp ((d.split X.rep).proj i)
  refine ⟨G.σ (Representation.coeff X.rep f x), funext fun g => ?_⟩
  change g.eval (G.σ _) = _
  rw [← Point.inv_eval]
  exact Representation.coeff_eval X.rep f (G.pointDual g⁻¹) x

theorem proj_W {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) (i : F.P) :
    (d.split X.rep).proj i x ∈ d.W X.rep m :=
  (d.split X.rep).proj_mem (fun t _ => (d.split X.rep).level_stable m t) hx i

theorem matrix_prev {m : ℤ} {x : B} (hx : x ∈ d.W X.rep (m-1)) {i : F.P}
    (hi : d.height i = m) : d.matrix X e i x = 0 := by
  funext g
  rw [matrix_apply, ← X.act_rep, hx g⁻¹ i (show m-1 < d.height i by omega), map_zero]
  rfl

namespace Peaks
variable {d X e} (p : d.Peaks X e)
include p

theorem matrix_mem {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) {i : F.P}
    (hi : d.height i = m) : d.matrix X e i x ∈ d.nabla i := by
  subst m
  exact ⟨d.matrix_regular X e i x,
    fun g _ hu => (d.split X.rep).matrix_lower p.down _ hx g hu,
    fun g _ ht => (d.split X.rep).matrix_torus _ _ x g ht⟩

theorem W_neg {m : ℤ} (hm : m < 0) : d.W X.rep m = ⊥ := by
  by_contra hn
  let s := d.split X.rep
  obtain ⟨i,x,hx,hne,hi⟩ := s.highest p.up (s.level_stable m) (m := m)
    (fun _ h => s.bound h) hn
  have hle := d.W_weight X.rep hx hi.1 hne
  exact hm.not_ge ((d.height_nonneg ⟨i,(p.test i x hne hi).2⟩).trans hle)

theorem proj_test {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) {i : F.P}
    (hi : d.height i = m) (hn : (d.split X.rep).proj i x ≠ 0) :
    e ((d.split X.rep).proj i x) ≠ 0 ∧ i ∈ d.Λ :=
  p.test i _ hn ((d.split X.rep).proj_highest p.up hx hi)

/-- Detection on translates, with the complete lower step as kernel. -/
theorem kernel {m : ℤ} {x : B} (hx : x ∈ d.W X.rep m) :
    (∀ i : d.Λ, d.height i.val = m → d.matrix X e i.val x = 0) ↔ x ∈ d.W X.rep (m-1) := by
  refine ⟨fun hz g i hi => ?_, fun h i hi => d.matrix_prev X e h hi⟩
  change m-1 < d.height i at hi
  by_cases hi' : m < d.height i
  · exact hx g i hi'
  have he : d.height i = m := by omega
  by_contra hn
  rw [X.act_rep] at hn
  obtain ⟨hne,hi⟩ := p.proj_test (d.W_act X hx g) he hn
  have hh := congrFun (hz ⟨i,hi⟩ he) g⁻¹
  rw [matrix_apply, inv_inv] at hh
  exact hne hh

/-- The whole finite row at height m. -/
abbrev Row (p : d.Peaks X e) (m : ℤ) :=
  ∀ i : p.expansion.row m, d.nabla i.val.val

def rows (p : d.Peaks X e) (m : ℤ) : d.W X.rep m →ₗ[K] p.Row m :=
  LinearMap.pi fun i =>
    ((d.matrix X e i.val.val).domRestrict _).codRestrict _ fun x =>
      p.matrix_mem x.property (p.expansion.mem_row.mp i.property)

theorem rows_apply (m : ℤ) (x : d.W X.rep m) (i : p.expansion.row m) :
    (p.rows m x i).val = d.matrix X e i.val.val x.val := rfl

theorem rows_act (m : ℤ) (x : d.W X.rep m) (g : G.Point K) (i : p.expansion.row m) :
    p.rows m ⟨X.act g x.val,d.W_act X x.property g⟩ i =
      inducedAct d.weights i.val.val g (p.rows m x i) :=
  Subtype.ext (funext fun y => d.matrix_act _ _ _ _ _ y)

theorem rows_zero (m : ℤ) (x : d.W X.rep m) :
    p.rows m x = 0 ↔ x.val ∈ d.W X.rep (m-1) := by
  rw [← p.kernel x.property]
  refine ⟨fun h i hi => congrArg Subtype.val (congrFun h ⟨i,p.expansion.mem_row.mpr hi⟩),
    fun h => funext fun i => Subtype.ext (h i.val (p.expansion.mem_row.mp i.property))⟩

/-- The row of highest coefficients as a single element of the Cartan algebra. -/
def top (p : d.Peaks X e) (m : ℤ) : d.W X.rep m →ₗ[K] d.Cartan where
  toFun x := by
    let c : d.Λ → G.Point K → K := fun i =>
      if d.height i.val = m then d.matrix X e i.val x.val else 0
    have hf : (Function.support c).Finite := by
      apply (p.expansion.finite_height m).subset
      intro i hi
      by_cases h : d.height i.val = m
      · exact h.le
      · exact (hi (ite_eq_right h)).elim
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite c hf), fun i => ?_⟩
    change c i ∈ d.nabla i.val
    dsimp only [c]
    split
    · next h => exact p.matrix_mem x.property h
    · exact Submodule.zero_mem _
  map_add' x y := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change (if d.height i.val = m then d.matrix X e i.val (x.val+y.val) else 0) =
      (if d.height i.val = m then d.matrix X e i.val x.val else 0) +
      (if d.height i.val = m then d.matrix X e i.val y.val else 0)
    split <;> simp only [map_add, add_zero]
  map_smul' k x := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change (if d.height i.val = m then d.matrix X e i.val (k • x.val) else 0) =
      k • (if d.height i.val = m then d.matrix X e i.val x.val else 0)
    split <;> simp only [map_smul, smul_zero]

theorem top_coeff (m : ℤ) (x : d.W X.rep m) (i : d.Λ) :
    (p.top m x).val.coeff i =
      if d.height i.val = m then d.matrix X e i.val x.val else 0 := rfl

theorem top_row (m : ℤ) (x : d.W X.rep m) (i : p.expansion.row m) :
    (p.top m x).val.coeff i.val = (p.rows m x i).val := by
  rw [p.top_coeff, ite_eq_left (p.expansion.mem_row.mp i.property), p.rows_apply]

theorem top_mem (m : ℤ) (x : d.W X.rep m) : p.top m x ∈ d.cartanPiece d.height m :=
  fun i hi => by rw [p.top_coeff, ite_eq_right hi]

theorem top_prev (m : ℤ) (x : d.W X.rep m) (hx : x.val ∈ d.W X.rep (m-1)) :
    p.top m x = 0 := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [p.top_coeff]
  split
  · next hi => exact d.matrix_prev X e hx hi
  · rfl

theorem top_zero (m : ℤ) (x : d.W X.rep m) :
    p.top m x = 0 ↔ x.val ∈ d.W X.rep (m-1) := by
  refine ⟨fun h => (p.kernel x.property).mp fun i hi => ?_, p.top_prev m x⟩
  have he := p.top_coeff m x i
  rw [ite_eq_left hi, h] at he
  exact he.symm

theorem top_act (m : ℤ) (x : d.W X.rep m) (g : G.Point K) (i : d.Λ) (y : G.Point K) :
    (p.top m ⟨X.act g x.val,d.W_act X x.property g⟩).val.coeff i y =
      (p.top m x).val.coeff i (g⁻¹*y) := by
  rw [p.top_coeff, p.top_coeff]
  split
  · exact d.matrix_act _ _ _ _ _ _
  · rfl

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
