import PhaseTwo.GroundSequenceCut

/-! # Simultaneous rational exactness of stages and split exactness of layers -/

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
variable {B : Type} [AddCommGroup B] [Module K B] {W : G.frobeniusTwist.Representation B}
    {f : M →ₗ[K] B} {P Q : Submodule K M} {P' Q' : Submodule K B} 


structure SplitLayers (V : G.frobeniusTwist.Representation M)
    (W : G.frobeniusTwist.Representation B)
    (hp : P.map f = P') (hq : Q.map f = Q') extends ExactLayers V W hp hq where
  split : SplitExact kernel.layer source.layer target.layer
    (pieceIn P Q (LinearMap.ker f)) (pieceOut hp hq)

omit [CharP L 2] in
theorem cut_stable {T : Submodule K M} {D : ℤ → Submodule K M} {c : F.P → ℕ}
    (h : Refined d V T D c) (m : ℤ) : V.CoeffStable (D m) := by
  obtain ⟨J,_,hp⟩ := h.filtration
  obtain ⟨j,hj⟩ := hp m
  exact hj ▸ J.stable j

theorem split_layers [Algebra.FiniteType K A] (red : G.Reductive) (hs : Matches F σ)
    {D : ℤ → Submodule K M} (hd : Monotone D) (hv : ∀ m, V.CoeffStable (D m))
    (u : Modeled d V D) (k : Modeled d V (fun m => LinearMap.ker f ⊓ D m))
    (hf : V.Intertwines W f) (m : ℤ) (hp : (D (m-1)).map f = P') (hq : (D m).map f = Q') :
    Nonempty (SplitLayers V W hp hq) := by
  obtain ⟨e⟩ := exact_layers hp hq (hd (by omega)) hf (hv _) (hv _)
  obtain ⟨s⟩ := Model.split red hs e.quotients (k m e.kernel) (u m e.source)
  exact ⟨⟨e,s⟩⟩
end
end PhaseTwo.GroundSequence
