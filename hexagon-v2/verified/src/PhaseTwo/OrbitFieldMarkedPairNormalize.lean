import PhaseTwo.OrbitFieldMarkedPairLattice
import PhaseTwo.OrbitFieldMarkedPairFrame
import PhaseTwo.OrbitFieldMarkedPairOpposite

/-! A single transport makes both signs of all roots in the frame rational. -/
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
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

def moved (ι : H.Hom (G.extendField L)) (y : H.Point L) : Subgroup (H.Point L) :=
  (rational ι).comap (MulAut.conj y).toMonoidHom

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType L B]
    [IsAlgClosed L] in
theorem mem_moved {x y : H.Point L} :
    x ∈ moved ι y ↔ y * x * y⁻¹ ∈ rational ι := Iff.rfl

include red hs

theorem simultaneous (h : Matches ι e) (hc : ι.ClosedImmersion) {p : b.RootGroups}
    (fr : NCompatFrame p) (hb : b.RootSupport) (hd : b.NoDouble) (hr : b.RootRank) :
    ∃ t : TorusPoints L P.rank, ∀ a (ha : a ∈ posNegatedRoots b),
      contains (moved ι (P.T.τ t)) (fr.root a ha) := by
  let S := posNegatedRoots b
  choose u hu using fun i : simpleRoots S => choose_parameter red hs h hc hb hd hr
    (fr.root i.val (mem_simpleRoots.mp i.property).1)
    (mem_posNegatedRoots.mp (mem_simpleRoots.mp i.property).1).1
  obtain ⟨t,ht⟩ := prescribe (simple_independent (reversed hb) hb.positive) u
  refine ⟨t,frame_propagate fr hb hd hr _ ?_⟩
  intro a ha
  have he : character a t = u ⟨a,ha⟩ := ht ⟨a,ha⟩
  unfold contains
  rw [mem_moved,mem_moved,Parameter.scales,Parameter.scales,character_neg,he,mul_one,mul_one,Units.val_inv_eq_inv_val]
  exact hu ⟨a,ha⟩

end
end PhaseTwo.OrbitFieldMarkedPair
