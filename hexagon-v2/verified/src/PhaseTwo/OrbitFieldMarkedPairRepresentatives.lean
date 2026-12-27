import PhaseTwo.OrbitFieldMarkedPairFinite
import PhaseTwo.OrbitFieldMarkedPairLine

/-! One rational point, paired involution and integrated line per orbit label. -/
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

structure Representatives (red : G.Reductive) where
  point : coneClosures red → Null G
  partner : coneClosures red → Invol G
  curve : coneClosures red → (additiveLine K).Hom G
  paired : ∀ i, Pair red (point i) (partner i)
  canonical : ∀ i, Canonical red (point i) (curve i)
  cone : ∀ i, coneIdealAt red (point i) = i.val

theorem representatives (h : SplitField.Marked G L) : Nonempty (Representatives red) := by
  have aux (i : coneClosures red) :
      ∃ (p : Null G) (q : Invol G) (φ : (additiveLine K).Hom G),
        Pair red p q ∧ Canonical red p φ ∧ coneIdealAt red p = i.val := by
    obtain ⟨x,hx⟩ := (cone_mem_iff L).mp i.property
    obtain ⟨p,q,hp,⟨φ,hφ,_⟩,hf⟩ := (marked_reps red h x).forms
    exact ⟨p,q,φ,hp,hφ,hf.cone.eq hx⟩
  choose p q φ hp hφ hi using aux
  exact ⟨⟨p,q,φ,hp,hφ,hi⟩⟩

namespace Representatives
variable {red} (r : Representatives red)

theorem group (i : coneClosures red) :
    groupIdealAt red (r.partner i) = ((order red).symm i).val := by
  rw [order_symm,← r.cone i]
  exact (pair_matches red (r.paired i)).symm

theorem derivative (i : coneClosures red) :
    (r.curve i).tangent (LineField.unit K) = (r.point i).val :=
  LineField.derivative _ _ (r.canonical i)

theorem at_one (i : coneClosures red) :
    (r.curve i).point (linePoint K (1 : K)) = (r.partner i).val :=
  value (r.canonical i) (r.paired i)

theorem forms (i : coneClosures red) :
    Forms red i.val ((order red).symm i).val (extendNull red L (r.point i)) := by
  rw [← r.group i,← r.cone i]
  exact match_forms red (pair_matches red (r.paired i))

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
