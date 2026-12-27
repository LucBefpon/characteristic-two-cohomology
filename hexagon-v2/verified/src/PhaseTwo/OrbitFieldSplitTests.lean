import PhaseTwo.OrbitFieldSplit
import PhaseTwo.OrbitFieldSplitWitness
import PhaseTwo.OrbitFieldSplitContract

/-! # All orbit tests on the actual invariant rings -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {red : G.Reductive} {L : Type} [Field L] [Algebra K L] [CharP L 2]
    (E : Type) [Field E] [Algebra K E] [CharP E 2]

section
variable {S : ↥(G.coneAction red.smooth).lieInvariants →+ ↥(G.coneAction red.smooth).lieInvariants}
    (h : Simultaneous (G.coneAction red.smooth) (G.scalarCone L red.smooth)
      ((G.extendField L).coneAction (red.extendField L).smooth) S)

include h

theorem Simultaneous.cone_test {I : Ideal G.Cone}
    (hI : IsGeometric (G.scalarCone E red.smooth) ((G.extendField E).coneAction (red.extendField E).smooth) I)
    (x : (G.coneAction red.smooth).lieInvariants) (hx : x.val ∈ I) : (S x).val ∈ I := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.test red.smooth (G.scalarCone_extends E red.smooth) (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) hI x hx

theorem Simultaneous.cone_contracted [Algebra.IsSeparable K E]
    (q : (G.extendField E).Cone →ₐ[E] E)
    (x : (G.coneAction red.smooth).lieInvariants)
    (hx : ((G.extendField E).coneAction (red.extendField E).smooth).orbitAt q (G.scalarCone E red.smooth x.val) = 0) :
    ((G.extendField E).coneAction (red.extendField E).smooth).orbitAt q (G.scalarCone E red.smooth (S x).val) = 0 := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.contracted (G.scalarCone_extends E red.smooth) (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) q x hx
end

section
variable {S : ↥(G.involutionAction red.smooth).lieInvariants →+ ↥(G.involutionAction red.smooth).lieInvariants}
    (h : Simultaneous (G.involutionAction red.smooth) (G.scalarI L)
      ((G.extendField L).involutionAction (red.extendField L).smooth) S)

include h

theorem Simultaneous.group_test {I : Ideal G.Involutions}
    (hI : IsGeometric (G.scalarI E) ((G.extendField E).involutionAction (red.extendField E).smooth) I)
    (x : (G.involutionAction red.smooth).lieInvariants) (hx : x.val ∈ I) : (S x).val ∈ I := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.test red.smooth (G.scalarI_extends E) (G.scalarI_point E red.smooth) hI x hx

theorem Simultaneous.group_contracted [Algebra.IsSeparable K E]
    (q : (G.extendField E).Involutions →ₐ[E] E)
    (x : (G.involutionAction red.smooth).lieInvariants)
    (hx : ((G.extendField E).involutionAction (red.extendField E).smooth).orbitAt q (G.scalarI E x.val) = 0) :
    ((G.extendField E).involutionAction (red.extendField E).smooth).orbitAt q (G.scalarI E (S x).val) = 0 := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := E) red
  exact h.contracted (G.scalarI_extends E) (G.scalarI_point E red.smooth) q x hx
end
end
end PhaseTwo.OrbitFieldSplit
