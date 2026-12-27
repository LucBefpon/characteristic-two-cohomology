import QuotAtlasDegree
import QuotAtlasSpaces

/-! The two full choices of M_V in the dense case, with lower projection
to the given n-orbit in involutions in each case. -/
namespace QuotAtlas
open Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open PhaseTwo PhaseTwo.Orbit PhaseTwo.Rep PhaseTwo.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {Y : G.AlgebraAction B} {y : B →ₐ[K] K} {f : C →ₐ[K] Y.firstInvariants} {D n : ℕ}
    {Z : G.AlgebraAction C} {L : G.AlgebraAction R} {e : C ≃ₐ[K] R}
    {hf : Representation.FactorsFrobenius Z.rep} {hl : Representation.FactorsFrobenius L.rep}

def Presentation (red : G.Reductive) (Y : G.AlgebraAction B) (y : B →ₐ[K] K)
    (X : G.AlgebraAction R) (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  letI := red.domain
  QuotientConclusion Y y X j n ∧ SpaceConclusion Y y X j n ∧ OriginalDegree Y y j n

theorem reindexed_space [Algebra.FiniteType K B] (red : G.Reductive) (row : Y.OrbitRow y f F D)
    (hz : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (he : (Z.untwist red.smooth hf).Equivariant (L.untwist red.smooth hl) (untwistIso e).toAlgHom)
    (hr : Module.finrank K (Y.orbitDifferential y).range + n = D)
    {j : Untwist K R →ₐ[K] A} (hj : j.comp (untwistIso e).toAlgHom = Y.orbitRoot y f red.smooth) :
    Presentation red Y y (L.untwist red.smooth hl) j n := by
  have h : y = y.comp (Y.act (1 : G.Point K)⁻¹) := by rw [inv_one,act_one]; rfl
  have hj' : j = Y.orbitRoot y (f.comp e.symm.toAlgHom) red.smooth := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := (untwistIso e).surjective a
    exact DFunLike.congr_fun (hj.trans (root_reindex e).symm) b
  subst j
  have r := row_reindex row e
  have hy : L.Equivariant Y (Y.firstInvariants.val.comp (f.comp e.symm.toAlgHom)) :=
    equiv_reindex (s := red.smooth) (Z := Z) (hf := hf) (hl := hl) he hz
  exact ⟨construct red h r L hl hy hr,root_space red h r L hl hy hr,
    root_degree red h r L hl hy hr⟩

def DensePresentations (red : G.Reductive) (p : d.RootGroups) : Prop :=
  ∃ hn : p.n^2 = 1,
    let Y := G.involutionAction red.smooth
    let y := involutionEval p.n hn
    let X := G.coneAction red.smooth
    let x := psiPoint red ⟨p.n,hn⟩
    let z := coneEval x.val x.property
    Presentation red Y y (G.tateUntwist red.smooth) (tateRoot red hn) d.f ∧
    Presentation red Y y (firstUntwist Y red.smooth) (firstRoot red Y y) d.f ∧
    Presentation red Y y (firstUntwist X red.smooth) (firstRoot red X z) d.f

theorem dense_presentations (red : G.Reductive) (p : d.RootGroups) :
    DensePresentations red p := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hn,row,hr⟩ := dense_row red p
  have h : involutionEval p.n hn = (involutionEval p.n hn).comp
      ((G.involutionAction red.smooth).act (1 : G.Point K)⁻¹) := by
    rw [inv_one,act_one]
    rfl
  have hf := G.tate_factors red.smooth
  refine ⟨hn,⟨construct red h row G.tateAction hf (G.evalT_rational red.smooth) hr,
    root_space red h row G.tateAction hf (G.evalT_rational red.smooth) hr,
    root_degree red h row G.tateAction hf (G.evalT_rational red.smooth) hr⟩,?_,?_⟩
  · exact reindexed_space (Z := G.tateAction) (hf := hf)
      (L := firstAction (G.involutionAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := red.tateEvaluation)
      red row (G.evalT_rational red.smooth) (involutionV_equivariant red) hr (dense_pull red hn)
  · have he : (G.tateUntwist red.smooth).Equivariant (firstUntwist (G.coneAction red.smooth)
        red.smooth) (coneV red).toAlgHom := coneV_equivariant red
    have hm := cone_mark red ⟨p.n,hn⟩
    rw [coneV_eq] at he hm
    exact reindexed_space (Z := G.tateAction) (hf := hf)
      (L := firstAction (G.coneAction red.smooth) red.smooth)
      (hl := first_factors _ red.smooth) (e := (splitting red).symm.trans red.extEvaluation)
      red row (G.evalT_rational red.smooth) he hr hm

#print axioms reindexed_space
#print axioms dense_presentations

end
end QuotAtlas
