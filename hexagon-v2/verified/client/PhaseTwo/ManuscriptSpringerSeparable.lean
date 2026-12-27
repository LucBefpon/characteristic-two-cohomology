import PhaseTwo.ManuscriptSpringerRationalPoint

/-! # Separably rational points in a geometric principal open -/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A} [Algebra.FiniteType K A] [IsAlgClosed L]
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem dense_over (p : ℕ) [Fact p.Prime] [CharP K p] [IsPurelyInseparable E L] (hs : SmoothConnected G)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∀ (n : ℕ) (b : A), ∃ k : E, algebraMap E L k = (x^n).eval (1 ⊗ₜ[K] b) := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective p
  let i := G.towerIso E L
  have hi : i.inv.pull a ≠ 0 := by
    have e : i.hom.pull (i.inv.pull a) = a := by
      change (i.inv.comp i.hom).pull a = _
      rw [i.left]
      rfl
    exact fun h => ha (e.symm.trans ((congrArg i.hom.pull h).trans (map_zero _)))
  obtain ⟨x,hx,y,hy⟩ := Rational.group_dense p (hs.extend E) hi
  refine ⟨i.inv.point x,hx,fun n b => ⟨(y ^ n).eval ((1:E) ⊗ₜ[K] b),?_⟩⟩
  change (Point.extend (Algebra.ofId E L) (y^n)).eval ((1:E) ⊗ₜ[K] b) =
    (G.restrictPoint L L ((i.inv.point x)^n)).eval b
  rw [map_pow,hy,← map_pow,← G.towerIso_point E L,← map_pow,
    show (G.towerIso E L).hom.point (i.inv.point (x^n)) = x^n from i.hom_point _]
  rfl

theorem separable_dense (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra.IsAlgebraic K L] (hs : SmoothConnected G)
    {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
      ∀ (n : ℕ) (b : A), (x^n).eval (1 ⊗ₜ[K] b) ∈ separableClosure K L := by
  let E := separableClosure K L
  obtain ⟨x,hx,hy⟩ := dense_over (E := E) p hs ha
  refine ⟨x,hx,fun n b => ?_⟩
  obtain ⟨k,hk⟩ := hy n b
  rw [← hk]
  exact k.property

end
end PhaseTwo.ManuscriptSpringer
