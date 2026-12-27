import PhaseTwo.ManuscriptMinusculeFormula
import PhaseTwo.ManuscriptEarlyElevenParabolic
import CharTwo.HighestCycles
import CharTwo.SymbolSchemeBorel

/-!
# Nonvanishing on the actual first Frobenius kernel of the opposite Borel
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {P : AffineGroup K B} {ι : P.Hom G}

theorem lift_X (hp : Pinned p) (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.minus ≤ (ι.point (R := K)).range) :
    ∃ y : P.lie, ι.tangent y = (cascade p).X ∧ P.rsq y = 0 := by
  have h : (cascade p).X ∈ ι.tangent.range := by
    rw [tangent_image hi (P.separating_of_smooth sm),CascadeParameters.X]
    exact Submodule.sum_mem _ fun i _ =>
      (p.member i).minus.vector_in (fun t => hb ((p.member i).negative t).1)
  obtain ⟨y,hy⟩ := h
  refine ⟨y,hy,(ι.inj_tangent hi) ?_⟩
  rw [show ι.tangent (P.rsq y) = G.rsq (ι.tangent y) from ι.tangent_sq y,hy,
    cascade_X_rsq hp.red F d,map_zero]

theorem survives (hp : Pinned p) (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.minus ≤ (ι.point (R := K)).range)
    {z : G.polyD.cycles} (hz : G.model.atVector (cascade p).X z.val = 1) :
    ι.pullExt (G.barExt (G.cupClass z)) ≠ 0 := by
  obtain ⟨y,hy,hr⟩ := lift_X hp hi sm hb
  rw [ι.pullExt_barExt,ι.pullH_cupClass]
  intro he
  have h0 := P.barExt.injective (he.trans (map_zero P.barExt).symm)
  have hv : P.model.atVector y (ι.pullCycles z).val =
      G.model.atVector (ι.tangent y) z.val :=
    P.model.law.pull_eval G.model.law ι.tangent y z.val
  rw [hy,hz,← coneEval_poly y hr,← P.evalH_cupClass,h0,map_zero,map_zero] at hv
  exact zero_ne_one hv

theorem survives_borel (hp : Pinned p) {z : G.polyD.cycles}
    (hz : G.model.atVector (cascade p).X z.val = 1) :
    (Hull.incl F.minus).pullExt (G.barExt (G.cupClass z)) ≠ 0 := by
  have hi : (Hull.incl F.minus).ClosedImmersion := Hull.onto F.minus
  let := hi.finite_type
  exact survives hp hi F.negative.scheme.toClosedSolvable.smooth
    (Hull.rational F.minus F.negative.1.1).ge hz

end
end PhaseTwo.ManuscriptMinuscule
