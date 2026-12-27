import PhaseTwo.UpperFieldRecognitionTwist
import PhaseTwo.UpperFieldRational

/-!
# Ground-field highest-vector algebras from a split maximal torus

No subgroup has to be supplied. Its equations live in the relative
twist over K. A single choice provides coherent monoid coordinates on
the Ext, bar and Tate invariant algebras.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

theorem Matches.highest :
    (hs.subgroup red d).scheme.Smooth ∧ Upper (hs.subgroup red d).incl F ∧
      ∃ t : Triple red (hs.subgroup red d).incl d, Nonempty (SplitTriple t) :=
  ⟨hs.subgroup_smooth red d,hs.subgroup_upper red d,
    highest_split red (hs.subgroup_upper red d) d hs⟩

theorem SplitMaximal.highest {σ₀ : (splitTorus K r).Hom G} (h : SplitMaximal L σ₀) :
    ∃ (d : (h.flag red).Data) (U : G.frobeniusTwist.SubgroupEquations),
      U.scheme.Smooth ∧ Upper U.incl (h.flag red) ∧ Matches (h.flag red) (twistChart σ₀) ∧
        ∃ t : Triple red U.incl d, Nonempty (SplitTriple t) := by
  obtain ⟨d⟩ := (h.flag red).data_exists (red.extendField L)
  obtain ⟨s,u,e⟩ := (h.matches red).highest red d
  exact ⟨d,_,s,u,h.matches red,e⟩

theorem SplitMaximal.highest_twisted {τ : (splitTorus K r).Hom G.frobeniusTwist}
    (ht : SplitMaximal L τ) :
    let P := ordinaryFlag red (ht.flag (twist_red red))
    ∃ (d : P.Data) (U : G.frobeniusTwist.SubgroupEquations),
      U.scheme.Smooth ∧ Upper U.incl P ∧ Matches P τ ∧
        ∃ t : Triple red U.incl d, Nonempty (SplitTriple t) := by
  let P := ordinaryFlag red (ht.flag (twist_red red))
  obtain ⟨d⟩ := P.data_exists (red.extendField L)
  obtain ⟨s,u,e⟩ := (ht.twisted red).highest red d
  exact ⟨d,_,s,u,ht.twisted red,e⟩

end PhaseTwo.UpperField
