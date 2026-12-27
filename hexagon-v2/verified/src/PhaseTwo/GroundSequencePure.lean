import PhaseTwo.GroundSequenceEntry
import PhaseTwo.GroundSequenceRetract

/-! # Every embedding between pure layers of equal height splits over the ground field -/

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


variable [Algebra.FiniteType K A]

theorem pure_retract (red : G.Reductive) (hs : Matches F σ) (p : Form V Z) (q : Form W Y)
    (hp : PureLayer d Z m) (hq : PureLayer d Y m)
    (hj : V.TestMap W j) (hi : Function.Injective j) :
    ∃ a : D →ₗ[K] M, W.TestMap V a ∧ a.comp j = LinearMap.id := by
  let := hp.finite
  let := p.finite_rank.1
  obtain ⟨s⟩ := p.split hs red hp
  obtain ⟨a,ha⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let c := HeightKernel.multiplicity d Z ⊤
  let I := Index s.support c
  let u (k : I) := numbered (GroundFiltration.project σ V k.1.val).range k.2.val
  let o := d.orderSectionData (red.extendField L)
  have h (k : I) : d.W Y (d.height k.1.val) = ⊤ := by
    rw [s.height _ k.1.property,hq.upper]
  let f : D →ₗ[K] Block d s.support c := LinearMap.pi fun k =>
    (entry σ W k.1.val ((u k).comp a)).codRestrict _
      (q.entry_mem hs (h k) (o.parameters.contracts o.positive) _)
  refine retraction s hj f ?_ (fun k => entry_test σ W k.1.val ((u k).comp a))
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  refine p.detect hs hp s.positive (fun k => ?_)
  rw [← entry_extend σ k.1.val hj _ ha]
  exact congrArg Subtype.val (congrFun hx k)
end
end PhaseTwo.GroundSequence
