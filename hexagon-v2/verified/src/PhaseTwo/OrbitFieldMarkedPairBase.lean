import PhaseTwo.OrbitFieldMarkedPairTower

/-! Scalar extension embeds the closure posets and commutes with their correspondence. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]

omit [CharP K 2] [CharP E 2] in
theorem ideal_order {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra E S]
    {f : R →+* S} (h : Scalar.Extends K E f) (I J : Ideal R) :
    I.map f ≤ J.map f ↔ I ≤ J := by
  refine ⟨fun h₁ a ha => h.map_mem_iff.mp (h₁ (h.map_mem_iff.mpr ha)),Ideal.map_mono⟩

def coneBase : coneClosures red ↪o coneClosures (red.extendField E) where
  toFun i := ⟨i.val.map (G.scalarCone E red.smooth),(cone_base_iff E).mpr i.property⟩
  inj' := by
    let := (Geometric.reductions (R := E) red).1
    exact fun _ _ e => Subtype.ext
      (ideal_injective (G.scalarCone_extends E red.smooth) (congrArg Subtype.val e))
  map_rel_iff' := by
    intro a b
    let := (Geometric.reductions (R := E) red).1
    exact ideal_order E (G.scalarCone_extends E red.smooth) a.val b.val

def groupBase : involutionClosures red ↪o involutionClosures (red.extendField E) where
  toFun i := ⟨i.val.map (G.scalarI E),(group_base_iff E).mpr i.property⟩
  inj' := by
    let := (Geometric.reductions (R := E) red).2
    exact fun _ _ e => Subtype.ext
      (ideal_injective (G.scalarI_extends E) (congrArg Subtype.val e))
  map_rel_iff' := by
    intro a b
    let := (Geometric.reductions (R := E) red).2
    exact ideal_order E (G.scalarI_extends E) a.val b.val

theorem order_base (J : involutionClosures red) :
    order (red.extendField E) (groupBase red E J) = coneBase red E (order red J) :=
  Subtype.ext (order_extension E red J)

theorem inverse_base (I : coneClosures red) :
    (order (red.extendField E)).symm (coneBase red E I) = groupBase red E ((order red).symm I) :=
  Subtype.ext (inverse_extension E red I)

end
end PhaseTwo.OrbitFieldMarkedPair
