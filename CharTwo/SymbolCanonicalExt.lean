import CharTwo.CupCanonical
import CharTwo.DerivedAction

/-!
# Internal degree and conjugation on derived endomorphisms

Extend the nonnegative grading on derived endomorphisms by zero, in
the original cohomological units. The comparison preserves each piece
in both directions.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Canonical
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

def extDegree (j : ℤ) : Submodule K G.FirstExt :=
  if 0 ≤ j then G.FirstExtq j.toNat else ⊥

@[simp] theorem extDegree_nat (n : ℕ) : G.extDegree n = G.FirstExtq n := by
  simp [extDegree]

theorem extDegree_neg {j : ℤ} (h : j < 0) : G.extDegree j = ⊥ := by
  rw [extDegree, ite_eq_right (not_le.mpr h)]

set_option maxHeartbeats 1000000 in
theorem barExt_degree_iff (j : ℤ) (x : G.H) :
    G.barExt x ∈ G.extDegree j ↔ x ∈ G.cupDegree j := by
  rcases lt_or_ge j 0 with h | h
  · rw [G.extDegree_neg h, G.cupDegree_neg h, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun hx => G.barExt.injective (hx.trans (map_zero G.barExt).symm), fun hx => by rw [hx,map_zero]⟩
  rw [← Int.toNat_of_nonneg h, extDegree_nat, cupDegree_nat]
  exact G.barExt_mem_iff _ _

theorem extDegree_mul {i j : ℤ} {x y : G.FirstExt}
    (hx : x ∈ G.extDegree i) (hy : y ∈ G.extDegree j) : x*y ∈ G.extDegree (i+j) := by
  obtain ⟨x,rfl⟩ := G.barExt.surjective x
  obtain ⟨y,rfl⟩ := G.barExt.surjective y
  rw [← map_mul, G.barExt_degree_iff]
  exact G.cupDegree_mul ((G.barExt_degree_iff i _).mp hx) ((G.barExt_degree_iff j _).mp hy)

def extGrading : IndexedAlgebra K G.FirstExt ℤ where
  space := G.extDegree
  one := by
    rw [← map_one G.barExt, G.barExt_degree_iff]
    exact G.cupGrading.one
  mul := G.extDegree_mul

theorem extAction_graded : Graded G.extGrading G.extAction := by
  intro g j y hy
  obtain ⟨x,rfl⟩ := G.barExt.surjective y
  have he : G.extAction.act g (G.barExt x) = G.barExt (G.cupAction.act g x) :=
    AlgebraAction.Equivariant.on_act G.bar_to_ext g x
  rw [he]
  exact (G.barExt_degree_iff j _).mpr (G.cupAction_graded g j x ((G.barExt_degree_iff j _).mp hy))

def ExtCanonicalShift (D : ℕ) : Prop :=
  ∃ w : Omega G.extGrading D D, Generates w ∧
    ∀ g : G.Point K, G.extAction_graded.omegaAction D D g w = w

end
end CharTwo.AffineGroup
