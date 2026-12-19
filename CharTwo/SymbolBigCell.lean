import CharTwo.SymbolBiaction
import CharTwo.SymbolHighest

/-!
# Two-sided highest functions on the big cell

The chosen representative of the longest element is an involution
interchanging positive and negative root groups. Density is stated as
a concrete test on the coordinate algebra. The two weights of any
nonzero two-sided highest function then determine one another, and
normalization at the representative fixes the function uniquely.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {W : Weights K (G.Point K) Λ}

/-- Group and character data used to construct the two-sided filtration. -/
structure BigCell (W : Weights K (G.Point K) Λ) where
  unit : W.UnitLaws
  add : W.SumLaw
  split : W.Split G.regularL
  up : split.Raises
  down : split.Lowers
  diagonalUp : (add.restrict_split G.diagonal_biaction (bi_split split unit)).Raises
  n : G.Point K
  inv : n⁻¹ = n
  upper_inv : ∀ u ∈ W.upper, u⁻¹ ∈ W.upper
  opposite : ∀ u ∈ W.upper, n*u*n ∈ W.lower
  torus : ∀ t ∈ W.torus, n*t⁻¹*n ∈ W.torus
  normalizes : ∀ t ∈ W.torus, ∀ u ∈ W.upper, t⁻¹*u*t ∈ W.upper
  dense : ∀ a : A, (∀ u ∈ W.upper, ∀ t ∈ W.torus, ∀ v ∈ W.upper,
    G.regular a (u⁻¹*t⁻¹*n*v) = 0) → a = 0

namespace BigCell
variable (B : BigCell W)

abbrev weights : Weights K (G.Point K × G.Point K) (Λ × Λ) := Weights.pair B.unit
abbrev decomposition : B.weights.Split G.biaction := bi_split B.split B.unit
abbrev stages (m : ℕ) : Stage G.σ.toLinearMap := biStage B.split B.unit m
abbrev test : A →ₗ[K] K := B.n.eval.toLinearMap

theorem square_one : B.n * B.n = 1 := by
  simpa only [B.inv] using inv_mul_cancel B.n

include B in
theorem regular_injective : Function.Injective G.regular := by
  intro x y h
  apply sub_eq_zero.mp
  exact B.dense _ fun _ _ _ _ _ _ => by rw [map_sub,h,sub_self]; rfl

include B in
theorem opposite_dense (a : A) (h : ∀ u ∈ W.upper, ∀ t ∈ W.torus, ∀ v ∈ W.lower,
    G.regular a (u⁻¹*t⁻¹*v⁻¹) = 0) : a = 0 := by
  have hz : G.regularR B.n a = 0 := by
    apply B.dense
    intro u hu t ht v hv
    have he := h u hu t ht _ (B.opposite _ (B.upper_inv v hv))
    rw [G.regular_right]
    simpa only [mul_inv_rev, inv_inv, B.inv, mul_assoc] using he
  have he := congrArg (G.regularR B.n) hz
  rw [← mul_apply_eq_comp, ← map_mul, B.square_one, map_one, one_apply_eq_self, map_zero] at he
  exact he

include B in
theorem oppositeCell : OppositeCell W := by
  rintro _ ⟨a,rfl⟩ ha
  have hz := B.opposite_dense a ha
  rw [hz,map_zero]

theorem upper_left {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a) :
    W.Highest G.regularL i.1 a := by
  refine ⟨((G.commutesLR.eig_iff B.unit).mp ha.1).1,fun u hu => ?_⟩
  have he := ha.2 (u,1) ⟨hu,B.unit.upper⟩
  rwa [G.biaction_apply,map_one,one_apply_eq_self] at he

theorem upper_right {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a) :
    W.Highest G.regularR i.2 a := by
  refine ⟨((G.commutesLR.eig_iff B.unit).mp ha.1).2,fun u hu => ?_⟩
  have he := ha.2 (1,u) ⟨B.unit.upper,hu⟩
  rwa [G.biaction_apply,map_one,one_apply_eq_self] at he

theorem highest_iff {i : Λ × Λ} {a : A} :
    B.weights.Highest G.biaction i a ↔
      W.Highest G.regularL i.1 a ∧ W.Highest G.regularR i.2 a := by
  refine ⟨fun h => ⟨B.upper_left h,B.upper_right h⟩,?_⟩
  rintro ⟨hl,hr⟩
  refine ⟨(G.commutesLR.eig_iff B.unit).mpr ⟨hl.1,hr.1⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  rw [G.biaction_apply,hr.2 v hv,hl.2 u hu]

theorem highest_cell {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a)
    (u : G.Point K) (hu : u ∈ W.upper) (t : G.Point K) (ht : t ∈ W.torus)
    (v : G.Point K) (hv : v ∈ W.upper) :
    G.regular a (u⁻¹*t⁻¹*B.n*v) = W.χ i.1 t * B.n.eval a := by
  obtain ⟨hl,hr⟩ := B.highest_iff.mp ha
  rw [← G.regular_right,hr.2 v hv,mul_assoc,← G.regular_left,hl.2 u hu,
    ← G.regular_left,(W.mem_eig _).mp hl.1 t ht,map_smul]
  rfl

theorem highest_nonzero {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a)
    (hn : a ≠ 0) : B.n.eval a ≠ 0 := by
  intro hz
  apply hn
  exact B.dense a fun u hu t ht v hv => by rw [B.highest_cell ha u hu t ht v hv,hz,mul_zero]

theorem highest_unique {i : Λ × Λ} {a b : A} (ha : B.weights.Highest G.biaction i a)
    (hb : B.weights.Highest G.biaction i b) (he : B.n.eval a = B.n.eval b) : a = b := by
  apply sub_eq_zero.mp
  apply B.dense
  intro u hu t ht v hv
  rw [map_sub,Pi.sub_apply,B.highest_cell ha u hu t ht v hv,
    B.highest_cell hb u hu t ht v hv,he,sub_self]

def Matched (i : Λ × Λ) : Prop :=
  ∀ t ∈ W.torus, W.χ i.2 t = W.χ i.1 (B.n*t⁻¹*B.n)

theorem matched {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a)
    (hn : a ≠ 0) : B.Matched i := by
  obtain ⟨hl,hr⟩ := B.highest_iff.mp ha
  intro t ht
  have he : G.regular (G.regularR t a) B.n =
      G.regular (G.regularL (B.n*t⁻¹*B.n) a) B.n := by
    rw [regular_right,regular_left,mul_inv_rev,mul_inv_rev,inv_inv,B.inv,mul_assoc,
      mul_assoc,B.square_one,mul_one]
  rw [(W.mem_eig _).mp hr.1 t ht,(W.mem_eig _).mp hl.1 _ (B.torus t ht),
    map_smul,map_smul] at he
  exact mul_right_cancel₀ (B.highest_nonzero ha hn) he

theorem highest_inv {i : Λ × Λ} {a : A} (ha : B.weights.Highest G.biaction i a) :
    B.weights.Highest G.biaction i.swap (G.σ a) := by
  obtain ⟨hl,hr⟩ := B.highest_iff.mp ha
  apply B.highest_iff.mpr
  refine ⟨⟨right_weight hr.1,fun u hu => ?_⟩,⟨fun t ht => ?_,fun u hu => ?_⟩⟩
  · rw [← G.regular_inv',hr.2 u hu]
  · rw [← G.regular_inv,(W.mem_eig _).mp hl.1 t ht,map_smul]
    rfl
  · rw [← G.regular_inv,hl.2 u hu]

theorem selfdual_fixed {i : Λ} {a : A} (ha : B.weights.Highest G.biaction (i,i) a) :
    G.σ a = a := by
  apply B.highest_unique (i := (i,i)) (B.highest_inv ha) ha
  rw [← Point.inv_eval,B.inv]

end BigCell
end
end CharTwo.AffineGroup
