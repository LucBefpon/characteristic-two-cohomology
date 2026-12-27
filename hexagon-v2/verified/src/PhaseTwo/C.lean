import PhaseTwo.CComparison
import PhaseTwo.SpectrumPoints

/-!
# Theorem C for every orbit closure and all corresponding points

The order isomorphism acts on the defining ideals, with the order on
both sides reversed relative to inclusion of closed subvarieties. The
equivalence on points is induced by restriction of the splitting to the
invariant rings. The four products use actual étale maps from principal
opens of the products, at one common residual label.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Symbol
open Orbit _root_.PhaseTwo.Span Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}

structure OrbitClosures (red : G.Reductive) (d : F.Data) : Prop where
  order_cone : ∀ I : groupClosures red, (RingHom.ker (initialMap G I.val).toRingHom).radical =
    (order red I).val.comap G.polyD.restrict.toRingHom
  simultaneous : ∃ S T, RestrictionSplitting (G.coneAction red.smooth) S ∧
      RestrictionSplitting (G.involutionAction red.smooth) T ∧
      ∀ x : G.FirstExt, T (groupEvalLie red (splitting red x)) =
        groupEvalLie red (splitting red ((coneEvalLie red).symm (S (coneEvalLie red x))))
  paired : ∀ x : Null G, PairedAlgebras.{u} red d x
  span : ∀ x : Null G, Vertex red x
  incidence : ∀ x x₀ : Null G,
    Interval.On red x (expPoint red x₀).val ↔ x₀.val ∈ Span.closure x
  invariants : ∀ x : Null G, groupRing red x = (groupAction red x).lieInvariants ∧
    lieRing red x = (lieAct red x).lieInvariants ∧
    Function.Bijective (Spectrum.groupMark (red := red) (x := x)) ∧
    Function.Bijective (Spectrum.lieMark (x := x) red)
  marks : ∀ (x : Null G) (e : lieRing red x ≃ₐ[K] groupRing red x),
    RestrictedSplitting red x e → ∀ (c : GroupCoord red x →ₐ[K] K)
      (Lx : Coord x.property →ₐ[K] K),
    Spectrum.pairOf e c = Lx ↔
      ∃ x₀ : Null G, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
        Lx.comp (lieRestrict x) = G.model.atVector x₀.val
  local_results : ∀ (x x₀ : Null G) (c : GroupCoord red x →ₐ[K] K)
      (Lx : Coord x.property →ₐ[K] K),
    c.comp (groupRestrict red x) = (expPoint red x₀).val.eval →
    Lx.comp (lieRestrict x) = G.model.atVector x₀.val →
    EqualAt c Lx ∧ ((expPoint red x₀).val ≠ 1 → Spectrum.Products d x₀ c Lx)

theorem theoremC (red : G.Reductive) (d : F.Data) : OrbitClosures.{u} red d :=
  ⟨tangent_order red, theoremC_splitting red, theoremC_orbit red d, Span.vertex red,
    Slice.paired_incidence red, fun x =>
      ⟨(groupAction red x).first_eq_lie, (lieAct red x).first_eq_lie,
        Spectrum.group_marks red x, Spectrum.lie_marks red x⟩,
    fun _ _ he _ _ => Spectrum.pairOf_iff he, fun _ _ _ _ hc hl =>
      ⟨Slice.comparison hc hl, Spectrum.products d hc hl⟩⟩

theorem theoremC_exists (red : G.Reductive) : ∃ (F : G.Flag) (d : F.Data), OrbitClosures.{u} red d := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ⟨F,d,theoremC red d⟩

end
end PhaseTwo
