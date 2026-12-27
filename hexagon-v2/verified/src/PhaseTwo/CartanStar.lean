import PhaseTwo.CartanStarQuotient

/-!
# Absolute star orbits and intrinsic rational summands

The geometric orbit set, defined without a splitting chart for the algebra,
is canonically identified with the intrinsic minimal idempotents as soon as
one chart over a finite Galois splitting field is available. This identification
commutes with every change of positive pair and of splitting extension.
-/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]

    {F : ((G.extendField E).extendField L).Flag} {F' : ((G.extendField M).extendField L).Flag}
    {d : F.Data} {d' : F'.Data}
    [CharP E 2] [CharP M 2]
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P P' : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (v : WeightBlock.Chart X J P' d')
    (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    {ρ' : (splitTorus M F'.rank).Hom (G.extendField M).frobeniusTwist}
    (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')


section
omit [CharP E 2] [CharP M 2]

def changeOrbits (d : F.Data) (d' : F'.Data) : Orbits red d' → Orbits red d :=
  Quotient.map (compareLabels red d d') (by
    rintro i j ⟨σ,h⟩
    exact ⟨σ,by rw [compare_val,compare_val,← compare_based,h]⟩)

def compareOrbits (d : F.Data) (d' : F'.Data) : Orbits red d' ≃ Orbits red d where
  toFun := changeOrbits red d d'
  invFun := changeOrbits red d' d
  left_inv x := by
    obtain ⟨i,rfl⟩ := orbitOf_onto red d' x
    change orbitOf red d' (compareLabels red d' d (compareLabels red d d' i)) = _
    rw [compareLabels_trans,compareLabels_self]
  right_inv x := by
    obtain ⟨i,rfl⟩ := orbitOf_onto red d x
    change orbitOf red d (compareLabels red d d' (compareLabels red d' d i)) = _
    rw [compareLabels_trans,compareLabels_self]

theorem compareOrbits_apply (j : d'.Λ) : compareOrbits red d d' (orbitOf red d' j) =
    orbitOf red d (compareLabels red d d' j) := rfl

theorem compareOrbits_self (x : Orbits red d) : compareOrbits red d d x = x := by
  obtain ⟨i,rfl⟩ := orbitOf_onto red d x
  rw [compareOrbits_apply,compareLabels_self]

theorem compareOrbits_trans {N : Type} [Field N] [Algebra K N] [Algebra N L]
    [IsScalarTower K N L] {F'' : ((G.extendField N).extendField L).Flag} {d'' : F''.Data}
    (x : Orbits red d'') :
    compareOrbits red d d' (compareOrbits red d' d'' x) = compareOrbits red d d'' x := by
  obtain ⟨i,rfl⟩ := orbitOf_onto red d'' x
  rw [compareOrbits_apply,compareOrbits_apply,compareOrbits_apply,compareLabels_trans]
end

variable [FiniteDimensional K E] [FiniteDimensional K M] [IsGalois K E] [IsGalois K M]
    [Normal K L]

theorem orbitLabel_natural (x : Orbits red d') :
    orbitLabel u red hs (compareOrbits red d d' x) = orbitLabel v red hs' x := by
  obtain ⟨i,rfl⟩ := orbitOf_onto red d' x
  rw [compareOrbits_apply,orbitLabel_apply,orbitLabel_apply,
    ← compareIndices_apply u v red hs hs',compare_label]

omit [CharP M 2] [FiniteDimensional K M] [IsGalois K M] in
theorem orbitLabel_independent (v : WeightBlock.Chart X J P' d)
    {ρ' : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs' : UpperField.Matches F ρ') : orbitLabel u red hs = orbitLabel v red hs' := by
  apply Equiv.ext
  intro x
  exact (congrArg (orbitLabel u red hs) (compareOrbits_self red x).symm).trans
    (orbitLabel_natural u v red hs hs' x)

end
end PhaseTwo.CartanStar
