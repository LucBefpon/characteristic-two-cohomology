import PhaseTwo.DAbsoluteTests
import PhaseTwo.BAbsolute

/-! # Theorem D over the ground field with the absolute chart of Theorem B -/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open LineField KernelField
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open NormalField
open OrbitField OrbitFieldMarkedPair OrbitFieldStabilizer UpperField

/-- One choice works for every geometric comparison field, every choice
of flag data on the matched flag and every natural integrating family. -/
def absoluteIntegration : Prop :=
  ∃ (Y : G.AlgebraAction (Norm G.Cone)) (Z : G.AlgebraAction (Norm G.Involutions)),
    Lift (G.coneAction red.smooth) Y ∧ Lift (G.involutionAction red.smooth) Z ∧
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hf : FiniteDimensional K E)
      (hg : IsGalois K E),
      letI := hf
      letI := hg
      ∃ (n : ℕ) (σ : (splitTorus E n).Hom (G.extendField E)),
        Finite (coneClosures (red.extendField E)) ∧
        (∃ r : Representatives (red.extendField E), r.Universal ∧
          ∃ i : coneClosures (red.extendField E),
            Dense (red.extendField E) (r.point i) ∧ DenseInvol (red.extendField E) (r.partner i) ∧
            Pair (red.extendField E) (r.point i) (r.partner i) ∧
            LineField.Canonical (red.extendField E) (r.point i) (r.curve i) ∧
            (Fixes (r.point i) (r.partner i) ↔ DerivedCover.Absolute red) ∧
            (EqualStabilizers (red.extendField E) (r.point i) (r.partner i) ↔
              DerivedCover.Absolute red) ∧
            (LineTest (r.point i) (r.curve i) ↔ DerivedCover.Absolute red) ∧
            (coneNumber (red.extendField E) (r.point i) = 0 ↔ DerivedCover.Absolute red) ∧
            (groupNumber (red.extendField E) (r.partner i) = 0 ↔ DerivedCover.Absolute red)) ∧
        ∀ (L : Type) [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L],
          letI := Algebra.compHom L (algebraMap K E)
          letI := IsScalarTower.of_compHom K E L
          ∃ ht : SplitMaximal L σ, AbsoluteChart red ht ∧
            Nonempty (ht.flag (red.extendField E)).Data ∧
            ∀ d : (ht.flag (red.extendField E)).Data,
              Nonempty (NormalOrbit.Filtered red Z d) ∧
              ∀ u : LineFamily.Family G, LineFamily.Natural u → LineFamily.Integrates red u →
                List.TFAE (integrationTests red d Y u)

theorem theoremD_absolute :
    (∃! u : LineFamily.Family G, LineFamily.Natural u ∧ LineFamily.Integrates red u) ∧
    (∀ u : LineFamily.Family G, LineFamily.Natural u → LineFamily.Integrates red u →
      ∀ (D : Type) [Field D] [Algebra K D] [CharP D 2] [PerfectRing D 2],
        Function.Bijective (u D) ∧ ∀ p, Paired red p (u D p)) ∧
    absoluteIntegration red := by
  obtain ⟨h,h'⟩ := theoremD_natural_integration red
  obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := NormalField.lifts red
  obtain ⟨E,hf,hg,n,σ,hs,hfin,hr⟩ := OrbitFieldMarkedPair.finite_tests red
  refine ⟨h,h',Y,Z,hY,hZ,E,hf,hg,n,σ,hfin,hr,?_⟩
  intro L _ _ _ _
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  have ht := hs L
  let F := ht.flag (red.extendField E)
  have hc : ∀ t, (σ.scalarExtension L).point (parameter E t) = F.T.τ t :=
    ht.chart (red.extendField E)
  refine ⟨ht,theoremB_absolute_chart red ht,F.data_exists ((red.extendField E).extendField L),
    fun d => ⟨NormalOrbit.inv_filtered (F := F) hc red d hZ.model.equivariant,?_⟩⟩
  exact fun u hn hu => theoremD_absolute_tests red (F := F) hc d Y u hY hn hu

end
end PhaseTwo
