import FrobBridgeSourceTargets
import QuotAtlasPaired
import QuotAtlasDense

/-! Specialize to the unshifted marks, without changing a previously
chosen chart splitting. All normality data for the sources are derived. -/
namespace FrobBridge
open Char2Atlas QuotAtlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo.Orbit PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 160000

variable {K A B T : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {Y : G.AlgebraAction B}
    {y z : B →ₐ[K] K} {g : G.Point K} {f : T →ₐ[K] Y.firstInvariants} {N : ℕ}

theorem root_targets (red : G.Reductive) (e : z = y.comp (Y.act g⁻¹))
    (row : Y.OrbitRow z f F N) (Z : G.AlgebraAction T)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    {C : Untwist K T →+ Untwist K T} (h : Atlas.Splitting d (Z.untwist red.smooth hf) C)
    {H : Further (Z.untwist red.smooth hf)} (ha : Additional red (Z.untwist red.smooth hf) H) :
    SourceAndTargets red d (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) C H := by
  let := source_domain red row
  let := source_finite red row
  let := source_normal red row
  exact source_and_targets
    (root_splitting red e row Z hf he (simultaneous red h).on_opens)
    (root_embeddings red e row Z hf he (GivenSheaf.descent red h) ha)

theorem dense_targets (red : G.Reductive) {C : Untwist K G.T →+ Untwist K G.T}
    (h : OnCharts d (G.tateUntwist red.smooth) C) (p : d.RootGroups) :
    ∃ hn : p.n^2 = 1,
      let X := G.tateUntwist red.smooth
      Chart p X (G.σ.comp (tateRoot red hn)) ∧
      SourceAndTargets red d X (tateRoot red hn) C (splittingOnly X) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,row,_⟩ := dense_row red p
  have hm : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  have hc := Atlas.splitting red h
  exact ⟨hn,inverse_chart red p hn,root_targets red hm row G.tateAction
    (G.tate_factors red.smooth) (G.evalT_rational red.smooth) hc
    (no_additional (simultaneous red hc))⟩

theorem marked_targets (red : G.Reductive)
    (r : Y.OrbitRow (PhaseTwo.Rep.move Y y g) (AlgHom.id K Y.firstInvariants) F N)
    {C : Untwist K Y.firstInvariants →+ Untwist K Y.firstInvariants}
    (h : OnCharts d (firstUntwist Y red.smooth) C)
    (ho : OrbitResults red (firstUntwist Y red.smooth)) :
    let X := firstUntwist Y red.smooth
    SourceAndTargets red d X (firstRoot red Y y) C (orbits X) :=
  root_targets red (QuotAtlas.move_eq Y y g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth) (Atlas.splitting red h)
    (H := orbits _) ho

#print axioms root_targets
#print axioms dense_targets
#print axioms marked_targets

end
end FrobBridge
