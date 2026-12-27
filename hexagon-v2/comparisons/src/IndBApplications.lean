import IndBFiltration
import PhaseTwo.ManuscriptAB

/-!
The geometric good filtrations at the exact manuscript endpoints,
including the two actual linear kernels on inverse scalar twists.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open LeviCheck PhaseTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A B C D : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {G : AffineGroup K A} {L : AffineGroup K B} {F : G.Flag}
  (d : F.Data) (red : G.Reductive)
local notation "sep" => G.separating_of_smooth red.smooth

structure Restriction (X : G.AlgebraAction C) (Y : G.AlgebraAction D) (f : C →ₐ[K] D) : Prop where
  source : Nonempty (Series d red X.rep ⊤)
  equivariant : Representation.TestMap X.rep Y.rep f.toLinearMap
  onto : Function.Surjective f
  kernel : ∃ H : Series d red X.rep (LinearMap.ker f.toLinearMap),
    ∀ (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] C),
      (∃ n, x ∈ H.stageOver R n) ↔ x ∈ LinearMap.ker (f.toLinearMap.baseChange R)

/-- This preserves the actual kernel and extension-of-scalars condition. -/
theorem restriction_iff (X : G.AlgebraAction C) (Y : G.AlgebraAction D) (f : C →ₐ[K] D) :
    RationalRestriction d sep X Y f ↔ Restriction d red X Y f := by
  constructor
  · intro h
    obtain ⟨J,hJ,hs⟩ := h.source
    obtain ⟨I,hI,ht,he⟩ := h.kernel
    exact ⟨⟨Series.ofAlgebra red J (fun n => (hs n).2) hJ⟩,h.equivariant,h.onto,
      ⟨Series.ofSub red I ht hI,he⟩⟩
  intro h
  obtain ⟨J⟩ := h.source
  obtain ⟨I,he⟩ := h.kernel
  exact ⟨⟨J.toAlgebra,J.toAlgebra.rational sep,J.strict⟩,h.equivariant,h.onto,
    ⟨I.toSub,rational_sub I.toSub sep,I.strict,he⟩⟩

/-- Theorem B for both untwisted algebras, keeping the strict stages
selected by the release theorem. -/
theorem theoremB_filtrations :
    Nonempty (Series d red (G.extUntwist red.smooth).rep ⊤) ∧
    Nonempty (Series d red (G.tateUntwist red.smooth).rep ⊤) := by
  obtain ⟨⟨J,hJ,rJ⟩,⟨I,hI,rI⟩,_⟩ := (Manuscript.theoremB K).at_flag G red d
  exact ⟨⟨Series.ofAlgebra red J hJ rJ⟩,⟨Series.ofAlgebra red I hI rI⟩⟩

/-- The exact scheme-complement hypothesis of Manuscript.Weights.kernels.
There is no extra Levi reductivity or good restriction input. -/
theorem theoremB_kernels (ι : L.Hom G)
    (hι : ∃ ρ : (splitTorus K 1).Hom G, ABComplement.SchemeComplement ρ ι) :
    ∃ redL : L.Reductive, Nonempty L.Flag ∧ ∀ F : L.Flag, Nonempty F.Data ∧ ∀ e : F.Data,
      Restriction e redL ((G.extUntwist red.smooth).alongHom ι) (L.extUntwist redL.smooth)
        (Untwist.extend ι.pullExt) ∧
      Restriction e redL ((G.tateUntwist red.smooth).alongHom ι) (L.tateUntwist redL.smooth)
        (Untwist.extend ι.pullT) := by
  obtain ⟨redL,hF,hh⟩ := (Manuscript.theoremB K).kernels red ι hι
  refine ⟨redL,hF,fun F => ⟨(hh F).1,?_⟩⟩
  intro e
  obtain ⟨he,ht⟩ := (hh F).2 e
  exact ⟨(restriction_iff e redL _ _ _).mp he,(restriction_iff e redL _ _ _).mp ht⟩

#print axioms restriction_iff
#print axioms theoremB_filtrations
#print axioms theoremB_kernels

end IndB.Borel
