import ProjBridgeIntrinsic
import ProjBridgeFinite
import ProjBridgeStable

/-! On the supplied projective model one actual ample invertible sheaf
witnesses global F-regularity. Every ample invertible sheaf works. -/
noncomputable section
namespace ProjBridge
open Char2Atlas CharTwo ModSheaf
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]

/-- Smith's existential section-ring condition, with nonnegative powers. -/
def GloballyFRegular (P : GivenSheaf K E Y) : Prop :=
  ∃ (L : ModSheaf P) (hl : Invertible L), AmpleLine L ∧ StronglyFRegular (L.sectionAlgebra hl)

variable {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (p : Coordinates T) (a : P.Cover T)

namespace Coordinates

abbrev twisting := powerSheaf (p.hyperplane a) 1

theorem twisting_invertible : Invertible (p.twisting a) :=
  Power.invertible a _ 1

variable [PreirreducibleSpace Y] [Nonempty ι] [Finite ι] [∀ y, IsLocalRing (P.stalks y)]
    (sep : ClosedDiagonal a.charts)

omit [Nonempty ι] in
include sep in
theorem twisting_ample : AmpleLine (p.twisting a) :=
  ⟨ι, Frames.ofPower a (p.hyperplane a), by rw [Frames.ofPower_transition]; exact p.ample a sep⟩

variable [CharP K 2] [IsAlgClosed K]

omit [∀ y, IsLocalRing (P.stalks y)] in
include p a in
theorem for_sheaf (g : GlobalSections P.stalks)
    (L : ModSheaf P) (hl : Invertible L) (ha : AmpleLine L) :
    Algebra.FiniteType K (L.sectionAlgebra hl) ∧ StronglyFRegular (L.sectionAlgebra hl) :=
  p.every_ample a g ((L.ample_iff a (Classical.arbitrary ι) (L.frames hl)).mp ha)

include p a sep in
theorem global (g : GlobalSections P.stalks) : GloballyFRegular P :=
  ⟨p.twisting a,p.twisting_invertible a,p.twisting_ample a sep,
    (p.for_sheaf a g _ (p.twisting_invertible a) (p.twisting_ample a sep)).2⟩

include p a sep in
theorem global_of_stable (g : StableAll P) : GloballyFRegular P := by
  let i := Classical.arbitrary ι
  exact p.global a sep (global_sections a.cover ((a.charts i).pt ⊥) ((stable_iff a i).mpr g))

end Coordinates

variable [CharP K 2]

/-- Joint conclusion on the very supplied P. -/
structure ProjectiveConclusion (p : Coordinates T) (a : P.Cover T) : Prop where
  hyperplane : AmpleLine (p.twisting a)
  global : GloballyFRegular P
  all : ∀ (L : ModSheaf P) (hl : Invertible L), AmpleLine L →
    Algebra.FiniteType K (L.sectionAlgebra hl) ∧ StronglyFRegular (L.sectionAlgebra hl)
  stable : StableAll P

variable [IsAlgClosed K] [PreirreducibleSpace Y] [Nonempty ι] [Finite ι]
    [∀ y, IsLocalRing (P.stalks y)]

theorem Coordinates.conclude (sep : ClosedDiagonal a.charts) (g : GlobalSections P.stalks) :
    ProjectiveConclusion p a :=
  ⟨p.twisting_ample a sep,p.global a sep g,p.for_sheaf a g, (stable_iff a (Classical.arbitrary ι)).mp g.effective⟩

end ProjBridge
end
