import PhaseTwo.OrbitFieldMarkedPairRational
import PhaseTwo.OrbitFieldStabilizerMatch

/-! Simultaneous forms of the corresponding geometric orbit closures. -/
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
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}

theorem HasPair.pair (r : HasPair red x) :
    ∃ (p : Null G) (q : Invol G), Pair red p q ∧
      ∃ g : (G.extendField L).Point L, x.val = localAd g (KernelField.vector L p.val) ∧
        (expPoint (red.extendField L) x).val = g * extendPoint L q.val * g⁻¹ := by
  obtain ⟨p,q,hp,_,g,hg,he⟩ := r
  refine ⟨p,q,hp,g,?_,he⟩
  rw [hg,← vector_null L red p]
  rfl

theorem HasPair.reps (r : HasPair red x) : HasReps red x := by
  obtain ⟨p,q,_,g,hg,he⟩ := r.pair
  exact ⟨⟨p.val,g,hg⟩,q.val,(isConj_iff.mpr ⟨g,he.symm⟩).symm⟩

theorem HasPair.forms (r : HasPair red x) :
    ∃ (p : Null G) (q : Invol G), Pair red p q ∧ (∃! φ, Canonical red p φ) ∧
      Forms red (coneIdealAt red p) (groupIdealAt red q) x := by
  obtain ⟨p,q,hp,hφ,g,hg,he⟩ := r
  have hu : x.val = localAd g (KernelField.vector L p.val) := by
    rw [hg,← vector_null L red p]
    rfl
  have hv : IsConj (expPoint (red.extendField L) x).val (extendPoint L q.val) :=
    (isConj_iff.mpr ⟨g,he.symm⟩).symm
  exact ⟨p,q,hp,hφ,(cone_rep red hu).choose_spec,(group_rep red hv).choose_spec⟩

end
end PhaseTwo.OrbitFieldMarkedPair
