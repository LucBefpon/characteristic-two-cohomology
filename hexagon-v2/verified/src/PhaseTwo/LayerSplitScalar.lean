import PhaseTwo.LayerSplitLinear
import PhaseTwo.IsotypicPair
import PhaseTwo.GroundSequenceLayers

/-! # Descent using only the base change of the source and kernel cuts -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction
variable {K E A C D M N : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} (redH : H.Reductive) {f : C →+* D}
    {U : H.frobeniusTwist.AlgebraAction C} {U' : (H.extendField E).frobeniusTwist.AlgebraAction D}
    {V : H.frobeniusTwist.Representation M} {V' : (H.extendField E).frobeniusTwist.Representation N}
    {i : C →ₗ[K] M} {i' : D →ₗ[E] N}
    {P Q : Submodule K C} {P' Q' : Submodule E D} {R S : Submodule K M} {R' S' : Submodule E N}
    (h : Scalar.Extends K E f)
    (he : ∀ x, U'.ρ (f x) = FrobeniusAction.change (G := H) redH.smooth h (U.ρ x))
    (hp : extendSpace h P = P') (hq : extendSpace h Q = Q')
    (hkp : extendSpace h (LinearMap.ker i ⊓ P) = LinearMap.ker i' ⊓ P')
    (hkq : extendSpace h (LinearMap.ker i ⊓ Q) = LinearMap.ker i' ⊓ Q')
    {hr : P.map i = R} {hs : Q.map i = S} {hr' : P'.map i' = R'} {hs' : Q'.map i' = S'}

include he hp hq hkp hkq in
theorem scalar (hle : P ≤ Q) (e : ExactLayers U.rep V hr hs)
    (s : SplitLayers U'.rep V' hr' hs') : Nonempty (SplitLayers U.rep V hr hs) := by
  obtain ⟨p,hp'⟩ := piece_transport redH h he hkp hkq (inf_le_inf_left _ hle) e.kernel s.kernel
  obtain ⟨q,hq'⟩ := piece_transport redH h he hp hq hle e.source s.source
  have hi (x : Piece (LinearMap.ker i ⊓ P) (LinearMap.ker i ⊓ Q)) :
      q.e ((1:E) ⊗ₜ[K] pieceIn P Q (LinearMap.ker i) x) =
        pieceIn P' Q' (LinearMap.ker i') (p.e ((1:E) ⊗ₜ[K] x)) := by
    obtain ⟨y,rfl⟩ := project_onto _ _ x
    rw [pieceIn_project,hq',hp',pieceIn_project]
    apply congrArg (project P' Q')
    apply Subtype.ext
    rw [restrictSpace_tmul]
    exact (restrictSpace_tmul _ _ _ hkq 1 y).symm
  obtain ⟨r⟩ := split_exact p q e.quotients s.split hi
  exact ⟨⟨e,r⟩⟩

include he hp hq hkp hkq in
theorem of_split (hr : P.map i = R) (hs : Q.map i = S) (hle : P ≤ Q)
    (hi : U.rep.Intertwines V i) (sp : U.rep.CoeffStable P) (sq : U.rep.CoeffStable Q)
    (spl : Nonempty (SplitLayers U'.rep V' hr' hs')) : Nonempty (SplitLayers U.rep V hr hs) := by
  obtain ⟨e⟩ := exact_layers hr hs hle hi sp sq
  exact scalar redH h he hp hq hkp hkq hle e spl.some
end
end PhaseTwo.LayerSplit
