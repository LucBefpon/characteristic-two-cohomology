import PhaseTwo.LineFamilyUnique

/-! # The integration theorem over perfect extensions and the field of a line -/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open LineField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

/-- All equivariance and derivative requirements concern the ordinary
null vectors and involutions of the group over the extension field. -/
theorem theoremD_natural_integration :
    (∃! e : LineFamily.Family G, LineFamily.Natural e ∧ LineFamily.Integrates red e) ∧
    ∀ e : LineFamily.Family G, LineFamily.Natural e → LineFamily.Integrates red e →
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2],
      Function.Bijective (e L) ∧
      ∀ (x : G.Cone →ₐ[K] L) (a : G.FirstExt),
        x (onCone red a) = (e L x) (onGroup red a) := by
  refine ⟨LineFamily.exists_unique red,?_⟩
  intro e hn he L _ _ _ _
  rw [LineFamily.unique red e hn he]
  exact ⟨(points red L).bijective,fun x => paired red x⟩

theorem theoremD_perfect [PerfectRing K 2] :
    Rep.IntegrationEquivariant (LineField.exp red) ∧
    Function.Bijective (LineField.exp red) ∧
    (∀ x : Null G, Paired red (atNull x)
      (involutionEval (LineField.exp red x).val (LineField.exp red x).property)) ∧
    ∀ x : Null G, ∃! φ : (additiveLine K).Hom G,
      Canonical red x φ ∧ φ.tangent (unit K) = x.val ∧
      ∀ t : K, φ.point (linePoint K t) = (LineField.exp red (scale x t)).val :=
  ⟨exp_equivariant red,(LineField.exp red).bijective,fun x => exp_paired red x,fun x => integrates red x⟩

theorem theoremD_line_field (x : Null G) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ IsPurelyInseparable K E ∧
      (∀ z : E, z^2 ∈ Set.range (algebraMap K E)) ∧
      (∀ (L : Type) [Field L] [Algebra K L] [CharP L 2], Nonempty (E →ₐ[K] L) ↔
        ∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ∧
      (E = ⊥ ↔ ∃! φ, Canonical red x φ) ∧
      (∀ φ, Canonical red x φ → φ.tangent (unit K) = x.val) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] φ,
        Canonical red x φ ↔ ∀ t : L, φ.point (linePoint K t) = G.restrictPoint L L
          (line (red.extendField L) (extendNull red L x) t) :=
  ⟨field red x,LineField.finite red x,purely_inseparable red x,exponent red x,
    fun L _ _ _ => embedding_iff red x L,trivial_iff red x,fun _ => derivative red x,
    fun L _ _ _ _ φ => canonical_geometric_iff red x L φ⟩

end
end PhaseTwo
