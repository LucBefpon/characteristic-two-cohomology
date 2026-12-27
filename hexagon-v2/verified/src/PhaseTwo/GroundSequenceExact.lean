import PhaseTwo.GroundSequenceLayers

/-! # Simultaneous descent for the filtered source and its restriction kernel -/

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
open GroundFiltration UpperField HeightKernel HeightField ABDegree CharTwo.Symbol
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S] {i : R →+* S}
    [Algebra.FiniteType K A] {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S} (p : Geometric X Y i)
    {T : Submodule K R} {U : Submodule L (Untwist L S)}
variable {B : Type} [AddCommGroup B] [Module K B] {V₁ : G.frobeniusTwist.Representation B}
    {f : R →ₗ[K] B} {P' Q' : Submodule K B} {U₀ : Submodule L (Untwist L S)}


theorem split_cut (red : G.Reductive) (hs : Matches F σ)
    (A₀ : G.AlgebraAction R) (he : ∀ x, Y.ρ (i x) = p.scalar.coactionMap A (A₀.ρ x))
    {W : (G.extendField L).AlgebraAction (Untwist L S)} (hw : p.ordinary = W)
    {c : F.P → ℕ} (h : Known (red.extendField L) d W.rep U c)
    (h₀ : FiniteGood d W.rep U₀
      ((G.extendField L).separating_of_smooth (red.extendField L).smooth))
    (ht : Untwist.sub (extendSpace p.scalar T) = U)
    (ht₀ : Untwist.sub (extendSpace p.scalar (T ⊓ LinearMap.ker f)) = U₀)
    (hf : X.rep.Intertwines V₁ f) (m : ℤ)
    (hp : (T ⊓ (half (height red A₀)).space (m-1)).map f = P')
    (hq : (T ⊓ (half (height red A₀)).space m).map f = Q') :
    Nonempty (SplitLayers X.rep V₁ hp hq) := by
  let D (n : ℤ) := T ⊓ (half (height red A₀)).space n
  have hd : Monotone D := fun _ _ h => inf_le_inf_left _ ((half (height red A₀)).mono h)
  have hD := cut_descent p red hs A₀ he hw h ht
  refine split_layers red hs hd (cut_stable hD) (cut_model p red A₀ he hw h.good ht)
    ?_ hf m hp hq
  have ee : (fun n => LinearMap.ker f ⊓ D n) =
      (fun n => (T ⊓ LinearMap.ker f) ⊓ (half (height red A₀)).space n) := by
    funext n
    unfold D
    rw [← inf_assoc,inf_comm (LinearMap.ker f) T]
  rw [ee]
  exact cut_model p red A₀ he hw h₀ ht₀
end
end PhaseTwo.GroundSequence
