import CharTwo.VertexSchemeFlags
import CharTwo.VertexSchemeCanonical

/-!
# Test-algebra consequences of Theorem B

Both weight comparisons, the graded height comparison and the
character formula use the full torus functor. The canonical generator
belongs to the original grading and is fixed by the whole group scheme.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Canonical
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A}
    {F : G.Flag} (d : F.Data)

def schemeWeight [Infinite K] (V : G.Representation M) (a : F.P) : Submodule K M :=
  (d.weight V a).copy {x | ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
    V.onTest S ((Hull.incl F.T.τ.range).point ((F.T.chartEquiv S).symm t)) (1 ⊗ₜ[K] x) =
      ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x}
    (Set.ext fun x => (d.weight_laurent V a x).symm)

theorem schemeWeight_eq [Infinite K] (V : G.Representation M) (a : F.P) :
    d.schemeWeight V a = d.weight V a := Submodule.copy_eq _ _ _

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

def SchemeCharacterFormula : Prop :=
  ∀ q : ℕ, ∃ L : Finset d.Λ, (∀ i, i ∈ L ↔ d.degree i.val = q) ∧
    ∀ μ : F.P, Module.finrank K (Untwist.sub (G.Hq q) ⊓
        d.schemeWeight (G.cupUntwist red.smooth).rep μ : Submodule K _) =
      ∑ i ∈ L, Module.finrank K
        (d.schemeWeight (Induced.rep (G.separating_of_smooth red.smooth) d.weights i.val) μ)

theorem scheme_character : d.SchemeCharacterFormula red := by
  intro q
  obtain ⟨L,hL,hμ⟩ := (CharTwo.theoremB K G red F d).character.formula q
  refine ⟨L,hL,fun μ => ?_⟩
  let rank (U : Submodule K _) := Module.finrank K (Untwist.sub (G.Hq q) ⊓ U : Submodule K _)
  refine (congrArg rank (d.schemeWeight_eq (G.cupUntwist red.smooth).rep μ)).trans
    ((hμ μ).trans (Finset.sum_congr rfl fun i _ => ?_))
  let hd := G.separating_of_smooth red.smooth
  have h : d.schemeWeight (Induced.rep hd d.weights i.val) μ =
      d.weights.eig (inducedAct d.weights i.val) μ :=
    (d.schemeWeight_eq _ μ).trans (congrArg (fun π => d.weights.eig π μ)
      (Induced.onPoints hd d.weights i.val))
  exact congrArg (fun U : Submodule K (d.nabla i.val) => Module.finrank K U) h.symm

def SchemeGradedComparison : Prop :=
  ∃ (e : d.HeightIso (G.cupUntwist red.smooth))
      (Y : G.AlgebraAction (d.GrW (G.cupUntwist red.smooth))) (Z : G.AlgebraAction d.Cartan),
    (d.heightFiltration (G.cupUntwist red.smooth)).Induced (G.cupUntwist red.smooth) Y ∧
    d.Translates Z ∧ Y.Equivariant Z e.equiv.toAlgHom ∧
    Representation.TestMap Y.rep Z.rep e.equiv.toLinearMap ∧
    ∀ (q : ℕ) (z : d.GrW (G.cupUntwist red.smooth)),
      e.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist red.smooth) (Untwist.sub (G.Hq q)) z

theorem scheme_graded : d.SchemeGradedComparison red := by
  obtain ⟨e,he⟩ := (CharTwo.theoremB K G red F d).cohomological
  obtain ⟨Y,Z,hY,hZ,h₁,h₂,_⟩ := e.test (G.separating_of_smooth red.smooth)
  exact ⟨e,Y,Z,hY,hZ,h₁,h₂,he⟩

def SchemeCanonical : Prop :=
  ∃ (w : Omega G.cupGrading d.D d.D) (hw : Generates w)
      (V : ∀ j, G.Representation (Omega G.cupGrading d.D j)),
    (∀ j g x, (V j).onPoints g x = G.cupAction_graded.omegaAction d.D j g x) ∧
    (V d.D).coact w = w ⊗ₜ[K] (1 : A) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (c : S),
      (V d.D).onTest S g (c ⊗ₜ[K] w) = c ⊗ₜ[K] w) ∧
    ∀ i : ℤ, Module.Finite K (Omega G.cupGrading d.D (i+d.D)) ∧
      Representation.TestMap (V (i+d.D)) G.cupAction.rep
        ((G.cupGrading.space i).subtype.comp (hw.equiv i).symm.toLinearMap)

include red in
theorem scheme_canonical : d.SchemeCanonical := by
  have h := (CharTwo.theoremB K G red F d).canonical
  have t := h.test red.smooth
  exact ⟨t.choose,t.choose_spec.choose,h.rep red.smooth,h.rep_points red.smooth,
    t.choose_spec.choose_spec⟩

/-- The original theorem, together with its scheme interpretations. -/
structure SchemeTheoremB : Prop where
  original : d.TheoremBAt red.smooth
  tate : d.SchemeWeights red (G.tateUntwist red.smooth)
  cup : d.SchemeWeights red (G.cupUntwist red.smooth)
  graded : d.SchemeGradedComparison red
  character : d.SchemeCharacterFormula red
  canonical : d.SchemeCanonical

theorem schemeTheoremB : d.SchemeTheoremB red :=
  ⟨CharTwo.theoremB K G red F d,(d.schemeWeights red).1,(d.schemeWeights red).2,
    d.scheme_graded red,d.scheme_character red,d.scheme_canonical red⟩

end
end CharTwo.AffineGroup.Flag.Data
