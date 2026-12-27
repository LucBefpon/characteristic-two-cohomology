import PhaseTwo.GroundSequencePure
import PhaseTwo.GroundSequenceSection

/-! # Rational split exactness between pure height modules -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration UpperField HeightKernel Module
variable {D E : Type} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module L E]
    {W : G.frobeniusTwist.Representation D} {Y : (G.extendField L).Representation E}
    {j : M →ₗ[K] D} {m : ℤ}


/-- A finite good geometric model concentrated in one height, related
to the original representation by extension and inverse Frobenius. -/
def Model (d : F.Data) (V : G.frobeniusTwist.Representation M) (m : ℤ) : Prop :=
  ∃ (N : Type) (_a : AddCommGroup N) (_b : Module L N)
    (Z : (G.extendField L).Representation N), Nonempty (Form V Z) ∧ PureLayer d Z m

variable [Algebra.FiniteType K A]

theorem Model.split (red : G.Reductive) (hs : Matches F σ)
    {T : Type} [AddCommGroup T] [Module K T] {X : G.frobeniusTwist.Representation T}
    {f : D →ₗ[K] T} (h : UniversalExact V W X j f) (hk : Model d V m) (hy : Model d W m) :
    Nonempty (SplitExact V W X j f) := by
  obtain ⟨M₁,_,_,Z,⟨p⟩,hp⟩ := hk
  obtain ⟨M₂,_,_,Y,⟨q⟩,hq⟩ := hy
  obtain ⟨a,ha,hl⟩ := pure_retract red hs p q hp hq h.inclusion h.injective
  exact split_of_retract h a ha hl
end
end PhaseTwo.GroundSequence
