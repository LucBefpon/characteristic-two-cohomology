import PhaseTwo.CartanDecomposition

/-! # Exact labels in products of two ground summands -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}

def occurs (a b c : Label X J) : Prop :=
  ∃ x ∈ part a, ∃ y ∈ part b, c.val (x*y) ≠ 0

namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
variable [FiniteDimensional K E] [IsGalois K E]

theorem occurs_iff (a b c : (u.system red hs).Index) :
    occurs (u.labels red hs a) (u.labels red hs b) (u.labels red hs c) ↔
      ∃ i ∈ a.val, ∃ j ∈ b.val, i+j ∈ c.val :=
  ((u.multiplicative red hs).piece_support a b c).trans
    (u.system red hs).mem_productIndices

theorem bidegree (a : (u.system red hs).Index) :
    (u.canonical red hs).bidegree (u.labels red hs a) =
      (d.height ((u.system red hs).choose a).val,d.charDegree ((u.system red hs).choose a)) :=
  ((u.canonical red hs).bidegree_eq _ _).mpr ((u.part_iff red hs a _).mpr rfl)

theorem label_degree (a : (u.system red hs).Index) {i : d.Λ} (hi : i ∈ a.val) :
    (u.canonical red hs).bidegree (u.labels red hs a) = (d.height i.val,d.charDegree i) :=
  (u.bidegree red hs a).trans (((u.gradeHeight red hs).pair
    (u.gradeDegree red hs)).choose_mem hi)

theorem additive {a b c : Label X J} (h : occurs a b c) :
    (u.canonical red hs).bidegree c = (u.canonical red hs).bidegree a +
      (u.canonical red hs).bidegree b := by
  obtain ⟨a,rfl⟩ := (u.labels red hs).surjective a
  obtain ⟨b,rfl⟩ := (u.labels red hs).surjective b
  obtain ⟨c,rfl⟩ := (u.labels red hs).surjective c
  obtain ⟨i,hi,j,hj,hij⟩ := (u.occurs_iff red hs a b c).mp h
  rw [u.label_degree red hs a hi,u.label_degree red hs b hj,u.label_degree red hs c hij]
  apply Prod.ext
  · exact d.height_add _ _
  change d.charDegree (i+j) = d.charDegree i + d.charDegree j
  apply (Nat.cast_injective (R := ℤ))
  rw [Nat.cast_add,d.charDegree_eq ((red.extendField E).extendField L),
    d.charDegree_eq ((red.extendField E).extendField L),
    d.charDegree_eq ((red.extendField E).extendField L)]
  exact d.degree_add _ _

include red hs u in
theorem finite_product (a b : Label X J) :
    {c : Label X J | occurs a b c}.Finite := by
  obtain ⟨a,rfl⟩ := (u.labels red hs).surjective a
  obtain ⟨b,rfl⟩ := (u.labels red hs).surjective b
  refine (((u.system red hs).productIndices a b).finite_toSet.image (u.labels red hs)).subset ?_
  intro c hc
  obtain ⟨c,rfl⟩ := (u.labels red hs).surjective c
  exact ⟨c,((u.multiplicative red hs).piece_support a b c).mp hc,rfl⟩

end Chart
end
end PhaseTwo.WeightBlock
