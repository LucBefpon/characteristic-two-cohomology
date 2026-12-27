import PhaseTwo.UpperFieldSplit

/-! # Simultaneous torus weights, heights, cohomological grades and their tails -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {d : F.Data} {X : G.frobeniusTwist.AlgebraAction R}
    {J : Increasing K R} {D Z : ℕ → Submodule K R}
open HeightField AddMonoidAlgebra

/-- Coordinates in the geometric monoid algebra. All three families of
subspaces are compared on the entire scalar extension. -/
structure Presentation (v : H.Hom G.frobeniusTwist) (d : F.Data)
    (X : G.frobeniusTwist.AlgebraAction R)
    (J : Increasing K R) (D Z : ℕ → Submodule K R) where
  coords : v.invariants X →+* AddMonoidAlgebra L d.Λ
  scalar : Scalar.Extends K L coords
  height : ∀ m x, x ∈ extendSpace scalar ((J.space m).comap (v.invariants X).val.toLinearMap) ↔
    ∀ i, x.coeff i ≠ 0 → d.height i.val ≤ m
  degree : ∀ q x, x ∈ extendSpace scalar ((D q).comap (v.invariants X).val.toLinearMap) ↔
    ∀ i, x.coeff i ≠ 0 → d.degree i.val = q
  tail : ∀ q x, x ∈ extendSpace scalar ((Z q).comap (v.invariants X).val.toLinearMap) ↔
    ∀ i, x.coeff i ≠ 0 → q ≤ d.degree i.val
  weight : ∀ {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}, Matches F σ →
    ∀ (x : v.invariants X) (b : F.P), Weight σ X b x.val ↔
      ∀ i : d.Λ, i.val ≠ b → (coords x).coeff i = 0
  lines : ∀ {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}, Matches F σ →
    ∀ i : d.Λ, ∃ x : v.invariants X, ∃ c : L, c ≠ 0 ∧ coords x = single i c

variable (r : Presentation v d X J D Z)

theorem Presentation.height_ground (m : ℤ) (x : v.invariants X) :
    x.val ∈ J.space m ↔ ∀ i, (r.coords x).coeff i ≠ 0 → d.height i.val ≤ m :=
  (mem_ground_extend r.scalar _ x).symm.trans (r.height m _)

theorem Presentation.degree_ground (q : ℕ) (x : v.invariants X) :
    x.val ∈ D q ↔ ∀ i, (r.coords x).coeff i ≠ 0 → d.degree i.val = q :=
  (mem_ground_extend r.scalar _ x).symm.trans (r.degree q _)

theorem Presentation.tail_ground (q : ℕ) (x : v.invariants X) :
    x.val ∈ Z q ↔ ∀ i, (r.coords x).coeff i ≠ 0 → q ≤ d.degree i.val :=
  (mem_ground_extend r.scalar _ x).symm.trans (r.tail q _)

variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

/-- The ground algebra in split coordinates. -/
structure Split (r : Presentation v d X J D Z) where
  equiv : v.invariants X ≃ₐ[K] AddMonoidAlgebra K d.Λ
  support : ∀ x i, (equiv x).coeff i = 0 ↔ (r.coords x).coeff i = 0

theorem Presentation.split (hs : Matches F σ) : Nonempty (Split r) := by
  obtain ⟨f,hf⟩ := MonoidForm.split r.scalar (r.lines hs)
  exact ⟨⟨f,hf⟩⟩

variable {r} (s : Split r)

theorem Split.weight (hs : Matches F σ) (x : v.invariants X) (b : F.P) :
    Weight σ X b x.val ↔ ∀ i : d.Λ, i.val ≠ b → (s.equiv x).coeff i = 0 := by
  simp only [s.support,r.weight hs]

theorem Split.height (m : ℤ) (x : v.invariants X) :
    x.val ∈ J.space m ↔ ∀ i, (s.equiv x).coeff i ≠ 0 → d.height i.val ≤ m := by
  simp only [r.height_ground,Ne,s.support]

theorem Split.degree (q : ℕ) (x : v.invariants X) :
    x.val ∈ D q ↔ ∀ i, (s.equiv x).coeff i ≠ 0 → d.degree i.val = q := by
  simp only [r.degree_ground,Ne,s.support]

theorem Split.tail (q : ℕ) (x : v.invariants X) :
    x.val ∈ Z q ↔ ∀ i, (s.equiv x).coeff i ≠ 0 → q ≤ d.degree i.val := by
  simp only [r.tail_ground,Ne,s.support]

end PhaseTwo.UpperField
