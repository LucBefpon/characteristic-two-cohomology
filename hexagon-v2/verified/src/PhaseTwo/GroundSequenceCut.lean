import PhaseTwo.GroundSequenceModel
import PhaseTwo.GroundFiltrationOrdinary

/-! # Geometric purity of the rational layers of a degree cut -/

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


def Modeled (d : F.Data) (V : G.frobeniusTwist.Representation M)
    (D : ℤ → Submodule K M) : Prop :=
  ∀ (m : ℤ) (a : Pair V (D (m-1)) (D m)), Model d a.layer m

theorem cut_model (red : G.Reductive)
    (A₀ : G.AlgebraAction R) (he : ∀ x, Y.ρ (i x) = p.scalar.coactionMap A (A₀.ρ x))
    {W : (G.extendField L).AlgebraAction (Untwist L S)} (hw : p.ordinary = W)
    (h : FiniteGood d W.rep U
      ((G.extendField L).separating_of_smooth (red.extendField L).smooth))
    (ht : Untwist.sub (extendSpace p.scalar T) = U) :
    Modeled d X.rep (fun m => T ⊓ (half (height red A₀)).space m) := by
  subst W
  let D (m : ℤ) := T ⊓ (half (height red A₀)).space m
  have hd (m) : Untwist.sub (extendSpace p.scalar (D m)) = U ⊓ d.W p.ordinary.rep m := by
    unfold D
    rw [extend_inter,Geometric.ordinary,d.untwist_height,half_space,
      height_scalar p.scalar he red,height_closed (red.extendField L) Y d,← ht]
    exact Submodule.ext fun x => Iff.rfl
  intro m a
  obtain ⟨b,hb,_⟩ := quotient_data (red.extendField L) (hd (m-1)) (hd m) h
  have hle : D (m-1) ≤ D m := inf_le_inf_left _ ((half (height red A₀)).mono (by omega))
  obtain ⟨f⟩ := compare_piece p (P := D (m-1)) (Q := D m) rfl rfl hle
  exact ⟨_,_,_,b.layer,⟨f.form a b⟩,hb⟩
end
end PhaseTwo.GroundSequence
