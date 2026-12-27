import PhaseTwo.IsotypicMultiplicity
import PhaseTwo.IsotypicPair

/-! # The Galois-orbit decomposition of one height quotient in the original representation -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open HeightKernel HeightField FrobeniusAction
variable {K E A B C D : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] {G : AffineGroup K A} {H : AffineGroup K B}
    {f : C →+* D}
variable [Algebra.FiniteType K B] (redH : H.Reductive)
    {U : H.frobeniusTwist.AlgebraAction C} {V : (H.extendField E).frobeniusTwist.AlgebraAction D}
    {P Q : Submodule K C} {P' Q' : Submodule E D} (h : Scalar.Extends K E f)
    (he : ∀ x, V.ρ (f x) = FrobeniusAction.change (G := H) redH.smooth h (U.ρ x))
    (hp : extendSpace h P = P') (hq : extendSpace h Q = Q')
open GroundFiltration GaloisLayer
variable {L : Type} [Field L] [CharP L 2] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) {m : ℤ} {c : F.P → ℕ}

/-- The entries are the prescribed split coordinates after applying the canonical
base change on the actual nested pair. Multiplicities agree throughout each orbit. -/
def Layer (redH : H.Reductive) (d : F.Data) (f : C →+* D)
    (a : Decomposition U.rep P Q) (V : (H.extendField E).frobeniusTwist.AlgebraAction D)
    (P' Q' : Submodule E D) (m : ℤ) (c : F.P → ℕ) : Prop :=
  ∃ (b : Pair V.rep P' Q') (s : Split d b.layer m c)
    (g : Grouped (baseIso (G := H) E redH.smooth) s a),
    (∀ (w : E) (x : Q), ∃ hx : w • f x.val ∈ Q',
      g.change.e (w ⊗ₜ[K] project P Q x) = project P' Q' ⟨w • f x.val,hx⟩) ∧
    ∀ i l, g.index i = g.index l → c i.val = c l.val

variable [FiniteDimensional K E] [IsGalois K E]

include he hp hq hs in
theorem layer [Module.Finite K Q] (hle : P ≤ Q)
    (sp : U.rep.CoeffStable P) (sq : U.rep.CoeffStable Q)
    (spl : ∃ b : Pair V.rep P' Q', Nonempty (Split d b.layer m c)) :
    ∃ a : Decomposition U.rep P Q, Layer redH d f a V P' Q' m c := by
  obtain ⟨t⟩ := pair_exists sp sq
  obtain ⟨b,⟨s⟩⟩ := spl
  obtain ⟨p,hp⟩ := piece_transport redH h he hp hq hle t b
  have : Module.Finite K (Piece P Q) := Module.Finite.of_surjective _ (project_onto P Q)
  obtain ⟨a,u,hu,hm⟩ := grouped_with_change s t p (redH.extendField E) hs
  refine ⟨a,b,s,u,fun w x => ?_,hm⟩
  have hw := restrictSpace_tmul h Q Q' hq w x
  refine ⟨hw ▸ (restrictSpace h Q Q' hq (w ⊗ₜ[K] x)).property,?_⟩
  rw [hu,hp]
  exact congrArg (project P' Q') (Subtype.ext hw)
end
end PhaseTwo.Isotypic
