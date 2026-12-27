import PhaseTwo.SplitFieldFixed

/-! Maximality of the split torus is independent of the geometric test field. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open UpperField HeightConjugate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000

variable {K A D L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {σ : (splitTorus K r).Hom G}
    [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]

theorem chart_base (D : Type) [Field D] [Algebra K D]
    [Algebra D L] [IsScalarTower K D L] (h : SplitMaximal L σ) :
    SplitMaximal L (ofSplit (scalar D (asSplit σ))) := by
  let s := ofSplit (scalar D (asSplit σ))
  let j := G.towerIso D L
  suffices SplitMaximal L s from this
  ·
    apply of_geometric_chart (j.move_maximal h.maximal)
    intro t
    change _ = j.hom.point ((scalar_closed L (asSplit_closed h.1)).torus.τ t)
    rw [geometric_torus h.1]
    apply ((G.restrictPoint D L).injective.comp ((G.extendField D).restrictPoint L L).injective)
    change G.restrictPoint D L ((G.extendField D).restrictPoint L L _) =
      G.restrictPoint D L ((G.extendField D).restrictPoint L L _)
    rw [s.scalarExtension_point L,parameter,MulEquiv.apply_symm_apply,G.towerIso_point D L,
      σ.scalarExtension_point L,parameter,MulEquiv.apply_symm_apply]
    exact (congrArg (G.restrictPoint D L) (ofSplit_point _ t)).trans
      ((scalar_restrict D _ t).trans (asSplit_point _ _))

theorem descend_chart (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]
    [Algebra D L] [IsScalarTower K D L] (h : SplitMaximal L σ) :
    SplitMaximal D σ := by
  let s := ofSplit (scalar D (asSplit σ))
  have h' : SplitMaximal L s := chart_base D h
  apply of_geometric_chart ((asSplit_closed h'.1).maximal_iff.mp h'.ground)
  intro t
  apply (G.restrictPoint D D).injective
  rw [σ.scalarExtension_point D,parameter,MulEquiv.apply_symm_apply]
  change _ = G.restrictPoint D D ((asSplit s).hom D t)
  rw [asSplit_point]
  exact ((congrArg (G.restrictPoint D D) (ofSplit_point _ t)).trans
    ((scalar_restrict D _ t).trans (asSplit_point _ _))).symm

variable [Algebra.FiniteType K A] [CharP K 2]

theorem geometric_chart (red : G.Reductive) (h : SplitMaximal L σ) :
    SplitMaximal D σ := by
  let f : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) L := f.toRingHom.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) L :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  exact (descend_chart (AlgebraicClosure K) h).geometric red D

theorem marked (red : G.Reductive) (h : SplitField.Marked G L) : SplitField.Marked G D := by
  obtain ⟨r,σ,hσ⟩ := h.split
  exact (SplitField.marked_iff red).mpr ⟨r,σ,geometric_chart red hσ⟩

theorem marked_base (red : G.Reductive) (h : SplitField.Marked G L)
    (E : Type) [Field E] [Algebra K E] [CharP E 2]
    (T : Type) [Field T] [Algebra E T] [CharP T 2] [IsAlgClosed T] :
    SplitField.Marked (G.extendField E) T := by
  let := Algebra.compHom T (algebraMap K E)
  let := IsScalarTower.of_compHom K E T
  obtain ⟨r,σ,hσ⟩ := h.split
  exact (SplitField.marked_iff (red.extendField E)).mpr
    ⟨r,_,chart_base E (geometric_chart (D := T) red hσ)⟩

end
end PhaseTwo.OrbitFieldMarkedPair
