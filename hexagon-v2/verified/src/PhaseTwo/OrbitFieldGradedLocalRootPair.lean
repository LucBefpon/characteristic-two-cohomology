import PhaseTwo.OrbitFieldGradedLocalRootOrbit
import PhaseTwo.OrbitFieldMarkedPairForms
import PhaseTwo.OrbitFieldOver
import PhaseTwo.SplitFieldUniform

/-! # Descending actual roots on unnormalized orbit closure forms -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
    [Algebra E L] [IsScalarTower K E L]
include f

theorem marked_model (hs : SplitField.Marked (G.extendField E) L) :
    ∃ (p : Null (G.extendField E)) (q : KernelField.Invol (G.extendField E)),
      KernelField.Pair (red.extendField E) p q ∧
      I.map (G.scalarCone E red.smooth) = coneIdealAt (red.extendField E) p ∧
      J.map (G.scalarI E) = groupIdealAt (red.extendField E) q := by
  obtain ⟨y,hy⟩ := over E red x
  obtain ⟨p,q,hp,_,g⟩ := (OrbitFieldMarkedPair.marked_reps (red.extendField E) hs y).forms
  have hc := (hy.cone_iff I).mp f.cone
  have hg := (hy.group_iff J).mp f.group
  obtain ⟨_,_⟩ := Geometric.reductions (R := L) (red.extendField E)
  refine ⟨p,q,hp,?_,?_⟩
  · ext a
    rw [← ((G.extendField E).scalarCone_extends L (red.extendField E).smooth).map_mem_iff,
      show (I.map _).map _ = _ from hc,← g.cone,
      ((G.extendField E).scalarCone_extends L (red.extendField E).smooth).map_mem_iff]
  ext b
  rw [← ((G.extendField E).scalarI_extends L).map_mem_iff,
    show (J.map _).map _ = _ from hg,← g.group,
    ((G.extendField E).scalarI_extends L).map_mem_iff]

theorem root_forward (b : G.Involutions) {z : L ⊗[K] (G.Cone ⧸ I)}
    (hz : z^2 = (1:L) ⊗ₜ[K] Ideal.Quotient.mk I (forward red b)) :
    ∃ c : G.Cone ⧸ I, c^2 = Ideal.Quotient.mk I (forward red b) := by
  obtain ⟨D,_,_,_,_,hs⟩ := SplitField.uniform_witness red L
  obtain ⟨p,q,hp,hc,_⟩ := marked_model f D hs
  obtain ⟨hc',hg'⟩ := Geometric.reductions (R := D) red
  let := (red.extendField D).domain
  let := ((red.extendField D).extendField L).domain
  exact root_orbit (G.scalarCone_extends D red.smooth) hc
    ((congrArg _ (forward_field red D b)).trans ((paired_orbit hp).forward_eq _)) hz

theorem root_backward (a : G.Cone) {z : L ⊗[K] (G.Involutions ⧸ J)}
    (hz : z^2 = (1:L) ⊗ₜ[K] Ideal.Quotient.mk J (backward red a)) :
    ∃ c : G.Involutions ⧸ J, c^2 = Ideal.Quotient.mk J (backward red a) := by
  obtain ⟨D,_,_,_,_,hs⟩ := SplitField.uniform_witness red L
  obtain ⟨p,q,hp,_,hg⟩ := marked_model f D hs
  obtain ⟨hc',hg'⟩ := Geometric.reductions (R := D) red
  let := (red.extendField D).domain
  let := ((red.extendField D).extendField L).domain
  exact root_orbit (G.scalarI_extends D) hg
    ((congrArg _ (backward_field red D a)).trans ((paired_orbit hp).backward_eq _)) hz

end
end PhaseTwo.OrbitFieldGradedLocal
