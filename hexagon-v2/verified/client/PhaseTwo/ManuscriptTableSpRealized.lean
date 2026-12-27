import PhaseTwo.ManuscriptTableSpClasses

/-! # §9, evaluating the two orbit maps at specified lifts -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

namespace Sp

/-- All the printed quantities at a specified, nonidentity lift,
with the corresponding Lie point supplied by the theorem on lines. -/
structure Realized (red : G.Reductive) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (J : Finset F.P) (p r a m k : ℕ) (S : Set F.P) (n : G.Point K) : Prop where
  entry : Entry.{v} red d w J p r a 0 m k S
  nonidentity : n ≠ 1
  implements : F.Implements n w.toLinearMap
  square : n^2 = 1
  pair :
    let x := psiPoint red ⟨n,square⟩
    FaceConclusion.{v} red d J (groupAction red x) (groupU red x) ∧
    FaceConclusion.{v} red d J (lieAct red x) (lieU red x) ∧
    ringKrullDim (GroupCoord red x) = ↑m ∧
    ringKrullDim (Coord x.property) = ↑m ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval n square)).range = k ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval x.val x.property)).range = k

theorem Entry.realized {red : G.Reductive} {J : Finset F.P} {p r a m k : ℕ} {S : Set F.P}
    (e : Entry.{v} red d w J p r a 0 m k S) (hne : w ≠ LinearEquiv.refl ℤ F.P)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    Realized.{v} red d w J p r a m k S n := by
  have hni : n ≠ 1 := by
    intro he
    subst n
    exact hne (LinearEquiv.ext (fun z => DFunLike.congr_fun (hn.unique Implements.one) z))
  obtain ⟨hj,rfl⟩ := e.label
  refine ⟨e,hni,hn,hi,?_⟩
  intro x
  have hx : IsConj (expPoint red x).val n := by
    rw [show expPoint red x = ⟨n,hi⟩ from expPoint_psiPoint red _]
  obtain ⟨hg,hd,hr,_⟩ := e.geometry.orbits hn hi
  have hl := (deleted_face.{v} (d.index_geometry red).1 hj e.fixes hn hx).1
  rw [OmegaPos,Finset.card_eq_zero.mp e.obstruction,Finset.empty_inter,Finset.sdiff_empty] at hl
  obtain ⟨hdl,hdg,hrl,hrg⟩ := dimension_of_pair red d hn hi x hx
  exact ⟨hg,hl,hd,hdl.trans (hdg.symm.trans hd),hr,hrl.trans (hrg.symm.trans hr)⟩

/-- The same ranks for the manuscript's operators 1 − Ad(n) and ad(x). -/
theorem Realized.D_y {red : G.Reductive} {J : Finset F.P} {p r a m k : ℕ} {S : Set F.P}
    (e : Realized.{v} red d w J p r a m k S n) :
    let x := psiPoint red ⟨n,e.square⟩
    finrank K (LinearMap.id - localAd n).range = k ∧
    finrank K (G.model.ad x.val).range = k := by
  let := G.finite_lie
  intro x
  obtain ⟨_,_,_,_,h₁,h₂⟩ := e.pair
  rw [OrbitRank.sameRank (involutionDifferential_ker red.smooth n e.square)] at h₁
  rw [OrbitRank.sameRank (coneDifferential_ker red.smooth x.val x.property)] at h₂
  rw [← diffOp_eq_sub]
  exact ⟨h₁,h₂⟩

end Sp

end
end PhaseTwo.ManuscriptTable
