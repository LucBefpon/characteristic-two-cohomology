import PhaseTwo.SeparablePointGroup

/-! # Separably rational points in a geometric principal open -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A} [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem dense_over [CharP E 2] (h : Pure E L) (red : G.Reductive)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∀ (n : ℕ) (b : A), ∃ k : E, algebraMap E L k = (x^n).eval (1 ⊗ₜ[K] b) := by
  let i := G.towerIso E L
  have hi : i.inv.pull a ≠ 0 := by
    have e : i.hom.pull (i.inv.pull a) = a := by
      change (i.inv.comp i.hom).pull a = _
      rw [i.left]
      rfl
    exact fun h => ha (e.symm.trans ((congrArg i.hom.pull h).trans (map_zero _)))
  obtain ⟨x,hx,y,hy⟩ := group_dense h (red.extendField E) hi
  refine ⟨i.inv.point x,hx,fun n b => ⟨(y ^ n).eval ((1:E) ⊗ₜ[K] b),?_⟩⟩
  change (Point.extend (Algebra.ofId E L) (y^n)).eval ((1:E) ⊗ₜ[K] b) =
    (G.restrictPoint L L ((i.inv.point x)^n)).eval b
  rw [map_pow,hy,← map_pow,← G.towerIso_point E L,← map_pow,
    show (G.towerIso E L).hom.point (i.inv.point (x^n)) = x^n from i.hom_point _]
  rfl

theorem separable_dense [CharP K 2] [Algebra.IsAlgebraic K L] (red : G.Reductive)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∀ (n : ℕ) (b : A), (x^n).eval (1 ⊗ₜ[K] b) ∈ separableClosure K L := by
  let E := separableClosure K L
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  obtain ⟨x,hx,hy⟩ := dense_over (E := E) pure red ha
  refine ⟨x,hx,fun n b => ?_⟩
  obtain ⟨k,hk⟩ := hy n b
  rw [← hk]
  exact k.property

end
end PhaseTwo.SeparablePoint
