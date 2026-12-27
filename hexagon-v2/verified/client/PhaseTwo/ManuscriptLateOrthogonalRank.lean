import PhaseTwo.ManuscriptLateSpinOrdinary
import PhaseTwo.ManuscriptLateSpinSource

/-! # Corollary 12.4, normal Gorenstein orbit closures upstairs in every rank -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest CharTwo.DegreeTable
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

/-- Pull the ordinary rank ideal back along the differential of the
vector map, evaluated at the universal point of the reduced cone. -/
def preimageIdeal (red : G.Reductive) (V : Family G n alt) (r : ℕ) : Ideal G.Cone :=
  let := infinitesimal_char red
  preideal G r ((V.ρ _ (generic G)).map (DualTest.slope K G.Cone))

theorem from_differential {red : G.Reductive} {V : Family G n alt} {T : SO.End n alt G.Cone}
    (h : Differential red V T) (i : Result red (preideal G r T)) :
    Result red (preimageIdeal red V r) := by
  let := infinitesimal_char red
  change V.ρ _ (generic G) = identityPlus T at h
  change Result red (preideal G r ((V.ρ _ (generic G)).map (DualTest.slope K G.Cone)))
  rw [h,slope_identityPlus]
  exact i

variable {F : G.Flag} {d : F.Data}

theorem preimage_vector (V : Orthogonal.Vector d n alt) (hr : 1 ≤ r)
    (hn : r ≤ n) (he : alt = true → Even r) :
    Result V.red (preimageIdeal V.red V.family r) :=
  from_differential V.differentiates (V.ordinary_preimage hr hn he)

theorem preimage_B (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeB n)) (hr : 1 ≤ r) (hu : r ≤ n) :
    Nonempty (Orthogonal.Vector d n false) ∧
      ∀ V : Orthogonal.Vector d n false, Result hs.reductive
        (preimageIdeal hs.reductive V.family r) :=
  ⟨Orthogonal.vectors_B hs hc hn ht,fun V => preimage_vector V hr hu (fun e => by contradiction)⟩

theorem preimage_D (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeD n hn)) (hr : 1 ≤ r) (hu : r ≤ n) (he : Even r) :
    Nonempty (Orthogonal.Vector d n true) ∧
      ∀ V : Orthogonal.Vector d n true, Result hs.reductive
        (preimageIdeal hs.reductive V.family r) :=
  ⟨Orthogonal.vectors_D hs hc hn ht,fun V => preimage_vector V hr hu (fun _ => he)⟩

variable (K)
theorem preimage_three :
    Result (Sp.reductive K 1) (preimageIdeal (Sp.reductive K 1) (cover₃ K) 1) :=
  from_differential (differential₃ K) (preimage₃ K)

theorem preimage_four :
    let red := Blocks.reductive (Sp.reductive K 1) (Sp.reductive K 1)
    Result red (preimageIdeal red (cover₄ K) 2) :=
  from_differential (differential₄ K) (preimage₄ K)

theorem preimage_five (hr : 1 ≤ r) (hu : r ≤ 2) :
    Result (Sp.reductive K 2) (preimageIdeal (Sp.reductive K 2) (cover₅ K) r) :=
  from_differential (differential₅ K) (preimage₅ K hr hu)

end
end PhaseTwo.ManuscriptLate.Small
