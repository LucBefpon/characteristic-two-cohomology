import PhaseTwo.CartanStarCancel
import PhaseTwo.CartanStarDiagonal

/-! # Split Cartan projections on the common geometric scalar extension -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct WeightBlock
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)


def geometricProjection (i : d.Λ) : Module.End L (L ⊗[K] R) :=
  let e := (cancelBaseChange K E L L R).toLinearEquiv
  e.toLinearMap.comp (((project u.iso i).baseChange L).comp e.symm.toLinearMap)

omit [Algebra.FiniteType K A] in
theorem geometric_apply (i : d.Λ) (x : L ⊗[E] (E ⊗[K] R)) :
    geometricProjection u i (cancelBaseChange K E L L R x) =
      cancelBaseChange K E L L R ((project u.iso i).baseChange L x) := by
  change cancelBaseChange K E L L R ((project u.iso i).baseChange L
    ((cancelBaseChange K E L L R).symm (cancelBaseChange K E L L R x))) = _
  rw [AlgEquiv.symm_apply_apply]

include red in
theorem geometric_commutes (i : d.Λ) (g : (G.extendField L).Point L) (x : L ⊗[K] R) :
    test X L g (geometricProjection u i x) = geometricProjection u i (test X L g x) := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply,← cancel_test,← cancel_test,geometric_apply,test_apply,
    (Representation.intertwines_test _ _ _).mp (u.equivariant red i)]
  rfl

omit [Algebra.FiniteType K A]
theorem geometric_idem (i : d.Λ) (x : L ⊗[K] R) :
    geometricProjection u i (geometricProjection u i x) = geometricProjection u i x := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply,geometric_apply,← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp,idempotent]

theorem geometric_orthogonal {i j : d.Λ} (hne : i ≠ j) (x : L ⊗[K] R) :
    geometricProjection u i (geometricProjection u j x) = 0 := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply,geometric_apply,← LinearMap.comp_apply,← LinearMap.baseChange_comp,
    WeightBlock.disjoint u.iso hne,LinearMap.baseChange_zero,LinearMap.zero_apply,map_zero]

theorem geometric_separate {x y : L ⊗[K] R}
    (h : ∀ i, geometricProjection u i x = geometricProjection u i y) : x = y := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  obtain ⟨y,rfl⟩ := (cancelBaseChange K E L L R).surjective y
  apply congrArg
  apply CharTwo.slice_ext
  intro f
  apply WeightBlock.separate u.iso
  intro i
  have hi := h i
  rw [geometric_apply,geometric_apply] at hi
  rw [slice_natural,slice_natural]
  exact congrArg (CharTwo.slice f) ((cancelBaseChange K E L L R).injective hi)

theorem geometric_layer (i : d.Λ) (x : L ⊗[K] R) :
    geometricProjection u i x ∈ (J (d.height i.val)).baseChange L := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply,cancel_space,GaloisProjection.submodule_iff]
  intro f
  exact (slice_natural f (project u.iso i) x) ▸ layer u.iso i (CharTwo.slice f x)

theorem geometric_off (i : d.Λ) {m : ℤ} (h : d.height i.val ≠ m) {x : L ⊗[K] R}
    (hx : x ∈ (J m).baseChange L) : geometricProjection u i x = 0 := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply]
  rw [cancel_space,GaloisProjection.submodule_iff] at hx
  refine (congrArg (cancelBaseChange K E L L R) ?_).trans (map_zero _)
  apply CharTwo.slice_ext
  intro f
  rw [map_zero]
  exact (slice_natural f (project u.iso i) x).symm.trans
    ((row_iff u.iso _ _).mp (hx f) i h)

theorem geometric_preserves (i : d.Λ) (m : ℤ) (x : L ⊗[K] R)
    (hx : x ∈ (J m).baseChange L) : geometricProjection u i x ∈ (J m).baseChange L := by
  by_cases h : d.height i.val = m
  · rw [← h]; exact geometric_layer u i x
  rw [geometric_off u _ h hx]
  exact Submodule.zero_mem _

end
end PhaseTwo.CartanStar
