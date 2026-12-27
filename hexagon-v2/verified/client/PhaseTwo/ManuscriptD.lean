import CharTwo.DirectA
import PhaseTwo.DRefineFull
import PhaseTwo.DLeviFull
import PhaseTwo.DLineFull

/-!
# Integration as a property of an arbitrary point function

No map on coordinate rings, inverse, restriction to a dense orbit, or
morphism on the full cone is supplied with the candidate function.
The first six entries of the equivalence are in the order of Theorem D.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.ConstantRees CharTwo.Extension.Integration
open CharTwo.ExtensionA204.ChowObstruction
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.DRefine
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Only the absolute type and abstract isomorphism are required for
the field clause. The cover itself is defined over the ground field. -/
theorem theoremD_field (red : G.Reductive) :
    DerivedCover.Absolute red ↔ Nonempty (G.Involutions ≃ₐ[K] G.Cone) :=
  (theoremD_scheme_field red).out 1 2

variable [IsAlgClosed K]
    {f : Null G → {g : G.Point K // g ^ 2 = 1}}

/-- Pullback on every involution by any inverse of the integrating map,
using precisely the three choices of comparisons fixed in A. -/
theorem pullback (red : G.Reductive) (he : IntegrationEquivariant f) (hl : IntegratesGroups f)
    (i : {g : G.Point K // g ^ 2 = 1} → Null G) (hi : Function.RightInverse i f)
    (m : Direct.Maps G red.smooth) (φ : G.FirstExt ≃ₐ[K] G.T) (hφ : IsSplitting G red φ)
    (y : {g : G.Point K // g ^ 2 = 1}) (a : G.FirstExt) :
    coneEval (i y).val (i y).property (m.cup a).val =
      involutionEval y.val y.property (m.tate (φ a)).val := by
  have h := (integration_characterization red f).mp ⟨he,hl⟩
  have hiy : i y = psiPoint red y := by
    apply (expEquiv red).injective
    exact (h ▸ hi y : expPoint red (i y) = y).trans (expPoint_psiPoint red y).symm
  rw [hiy,Direct.unique red m,(theoremA_splitting red).unique hφ (splitting_spec red),splitting_closed]
  exact psiPoint_eval red y a

def Tests (red : G.Reductive) (f : Null G → {g : G.Point K // g ^ 2 = 1})
    {F : G.Flag} (d : F.Data) : Prop :=
  letI := (paired_domains red).1
  letI := (paired_domains red).2
  List.TFAE [
    FunctionFieldMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∨
      FunctionFieldMap (G.coneAction red.smooth) (G.involutionAction red.smooth),
    ∃ e : G.Involutions ≃ₐ[K] G.Cone, ∀ x : Null G,
      involutionEval (f x).1 (f x).2 = (coneEval x.1 x.2).comp e.toAlgHom,
    ∀ (x : Null G) (v : G.lie), G.model.ad x.val v = 0 →
      ∀ t : K, localAd (f (scale x t)).val v = v,
    TypeAC d ∧ EtaleCover (Commutator.group red),
    GoodAt red d (G.coneAction red.smooth) ∨ GoodAt red d (DRefine.coneAction red),
    AbstractVarietyIso K G,
    StableAbstractVarietyIso K G,
    A1Contractible K G.Involutions,
    StableGood (G.separating_of_smooth red.smooth) d (DRefine.coneAction red) (inclusion K G.Cone),
    GoodAt red d (DRefine.coneAction red),
    ∃ x, DenseConeOrbit red x ∧ ∀ v : G.lie, G.model.ad x.val v = 0 → localAd (f x).val v = v]

structure Integration (red : G.Reductive) : Prop where
  unique : ∃! f : Null G → {g : G.Point K // g ^ 2 = 1},
    IntegrationEquivariant f ∧ IntegratesGroups f
  flags : Nonempty G.Flag ∧ ∀ F : G.Flag, Nonempty F.Data
  properties : ∀ f : Null G → {g : G.Point K // g ^ 2 = 1},
    IntegrationEquivariant f → IntegratesGroups f → Function.Bijective f ∧
    (∀ (i : {g : G.Point K // g ^ 2 = 1} → Null G), Function.RightInverse i f →
      ∀ (m : Direct.Maps G red.smooth) (φ : G.FirstExt ≃ₐ[K] G.T), IsSplitting G red φ →
      ∀ y a, coneEval (i y).val (i y).property (m.cup a).val =
        involutionEval y.val y.property (m.tate (φ a)).val) ∧
    ∀ (F : G.Flag) (d : F.Data), Tests red f d

theorem theoremD (red : G.Reductive) : Integration red := by
  refine ⟨unique_integration red,root_data_existence K G red,fun f he hl =>
    ⟨integration_bijective red he hl,pullback red he hl,?_⟩⟩
  intro F d
  rw [(integration_characterization red f).mp ⟨he,hl⟩]
  exact DRefine.theoremD red d

end
end PhaseTwo.Manuscript
