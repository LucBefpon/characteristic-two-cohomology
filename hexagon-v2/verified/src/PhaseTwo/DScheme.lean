import PhaseTwo.CoverDescent
import PhaseTwo.DerivedCoverCanonical
import PhaseTwo.DerivedCoverLevi
import PhaseTwo.DOrbit
import PhaseTwo.RepDOpen
import PhaseTwo.RepDMaps
import PhaseTwo.RepDSubalgebra
import PhaseTwo.RepDStable

/-!
# Theorem D using covering morphisms and the actual integral closures

Condition (4) uses a finite faithfully flat central isogeny to the derived
subgroup scheme. Over arbitrary fields both the source and the morphism
are defined over the original field. The absolute simple connectedness
condition is verified after extension to the algebraic closure.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria
set_option autoImplicit false
set_option maxHeartbeats 950000


variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem ground_cover_iff (G : AffineGroup K A) :
    DerivedCover.GroundCover G ↔
      DerivedCover.EtaleCover (G.extendField (AlgebraicClosure K)) :=
  DerivedCover.Descent.ground_iff (CoverField.descent G)

theorem absolute_cover_iff (red : G.Reductive) :
    DerivedCover.Absolute red ↔ Ground.Absolute red :=
  DerivedCover.absolute_iff red (CoverField.descent _)

/-- Conditions (4) and (6) with the actual covering group over K.
The stable comparison and contraction hold over K as well. -/
theorem theoremD_scheme_field (red : G.Reductive) :
    List.TFAE [DerivedCover.Absolute red, AbstractVarietyIso K G,
      StableAbstractVarietyIso K G, A1Contractible K G.Involutions,
      ∃! ψ, Ground.GeometricIntegration red (AlgebraicClosure K) ψ] := by
  rw [absolute_cover_iff]
  exact theoremD_field red

theorem theoremD_scheme_affine (red : G.Reductive) (j : ℕ) :
    DerivedCover.Absolute red ↔
      Nonempty (MvPolynomial (Fin j) G.Involutions ≃ₐ[K] MvPolynomial (Fin j) G.Cone) :=
  (absolute_cover_iff red).trans (full_affine_space red j)

variable [IsAlgClosed K] {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

/-- Any fixed flag may be used to test the filtration. The theorem
simultaneously provides the action on the ordinary integral closure. -/
theorem theoremD_scheme (red : G.Reductive) (d : F.Data) :
    letI := (paired_domains red).1
    letI := (paired_domains red).2
    ∃ Z : G.AlgebraAction (integralClosure G.Cone (FractionRing G.Cone)),
      Normalizes (G.coneAction red.smooth) Z (IsScalarTower.toAlgHom K G.Cone _) ∧
      List.TFAE [
        FunctionFieldMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∨
          FunctionFieldMap (G.coneAction red.smooth) (G.involutionAction red.smooth),
        ∃ e : G.Involutions ≃ₐ[K] G.Cone, ∀ x : Null G,
          involutionEval (expPoint red x).1 (expPoint red x).2 =
            (coneEval x.1 x.2).comp e.toAlgHom,
        ExpActsTriviallyOnKerAd red,
        DerivedCover.Geometric red,
        Nonempty (d.GoodFiltration (G.coneAction red.smooth)) ∨ Nonempty (d.GoodFiltration Z),
        AbstractVarietyIso K G,
        StableAbstractVarietyIso K G,
        A1Contractible K G.Involutions,
        GoodSubalgebra d Z (IsScalarTower.toAlgHom K G.Cone _),
        Nonempty (d.GoodFiltration Z),
        ∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x] := by
  let := (paired_domains red).1
  let := (paired_domains red).2
  obtain ⟨Z,hz,ht⟩ := cone_literal_tests red
  refine ⟨Z,hz,?_⟩
  rw [← full_function_fields red,← exp_iso_without_action red,DerivedCover.geometric_iff]
  have h := theoremD red
  have t := ht F d
  unfold LiteralTests at t
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 2 ↔ 4 := h.out 2 4
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 4 ↔ 5 := (h.out 4 5).trans (t.out 1 2)
  tfae_have 6 ↔ 4 := h.out 6 4
  tfae_have 7 ↔ 4 := h.out 7 4
  tfae_have 8 ↔ 4 := h.out 8 4
  tfae_have 9 ↔ 5 := (good_subalgebra_iff red d hz).trans (t.out 3 2)
  tfae_have 10 ↔ 5 := t.out 4 2
  tfae_have 11 ↔ 4 := h.out 10 4
  tfae_finish

/-- The orbit tests use the represented open orbits, the normalization
of the actual Lie closure and the derived subgroup of the moving Levi. -/
theorem theoremD_scheme_orbit (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      ∃ Z : G.AlgebraAction (integralClosure (Coord x.property) (FractionRing (Coord x.property))),
        Normalizes (closureAction red.smooth x.property) Z (IsScalarTower.toAlgHom K _ _) ∧
        List.TFAE [OpenOrbitRational red x, OpenExpIso red x, FixesKernelAt red x,
          DerivedCover.Geometric redL, Nonempty (d.GoodFiltration Z),
          OrbitAbstract red x, OrbitStable red x, OrbitContract red x,
          EqualSchemeStabilizers red x, GoodSubalgebra d Z (IsScalarTower.toAlgHom K (Coord x.property) _)] := by
  obtain ⟨redL,hι,ht,hp,_,he⟩ := DerivedCover.at_open_cell red d x hn ho
  obtain ⟨Z,hz,hg⟩ := orbit_literal_tests red x
  refine ⟨redL,hι,ht,hp,Z,hz,?_⟩
  have h := open_orbit_tests red x
  have t := hg F d
  unfold LiteralTests at t
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := he
  tfae_have 5 ↔ 3 := t.out 4 1
  tfae_have 6 ↔ 3 := (orbit_geometry red x).out 2 1
  tfae_have 7 ↔ 3 := (orbit_geometry red x).out 3 1
  tfae_have 8 ↔ 3 := (orbit_geometry red x).out 4 1
  tfae_have 9 ↔ 3 := h.out 8 3
  tfae_have 10 ↔ 3 := (good_subalgebra_iff red d hz).trans (t.out 3 1)
  tfae_finish

end
end PhaseTwo
