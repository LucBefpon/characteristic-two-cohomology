import PhaseTwo.ManuscriptTableG2

/-!
# The actual operators in the last numerical column

The two ranks equal the ranks of the orbit differentials by equality
of kernels. Include every paired Lie representative and both closure
dimensions at those points.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

universe v

variable {red : G.Reductive} {x : Null G} {J L : Finset F.P}
    {P R B C M D : ℕ} {S : Set F.P}

theorem Entry.geometry (e : Entry.{v} red d w J L P R B C M D S)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hc : IsConj (expPoint red x).val n) :
    FaceConclusion.{v} red d L (lieAct red x) (lieU red x) ∧
    FaceConclusion.{v} red d L (groupAction red x) (groupU red x) ∧
    ringKrullDim (Coord x.property) = ↑M ∧
    ringKrullDim (GroupCoord red x) = ↑M ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval x.val x.property)).range = D ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval n hi)).range = D ∧
    finrank K (LinearMap.id - localAd n).range = D ∧
    finrank K (G.model.ad x.val).range = D := by
  let := G.finite_lie
  obtain ⟨hL,hG⟩ := e.paired hn hc
  obtain ⟨_,hm,hr,_⟩ := e.orbits.orbits hn hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dimension_of_pair red d hn hi x hc
  have hz : IsConj (expPoint red (psiPoint red ⟨n,hi⟩)).val n := by rw [expPoint_psiPoint]
  have h := (dimension_of_pair red d hn hi _ hz).2.1.symm.trans hm
  have hk := h₃.trans (h₄.symm.trans hr)
  refine ⟨hL,hG,h₁.trans h,h₂.trans h,hk,hr,?_⟩
  rw [OrbitRank.sameRank (involutionDifferential_ker red.smooth n hi)] at hr
  rw [OrbitRank.sameRank (coneDifferential_ker red.smooth x.val x.property)] at hk
  rw [← diffOp_eq_sub]
  exact ⟨hr,hk⟩

theorem Entry.D_y (e : Entry.{v} red d w J L P R B C M D S)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    let x := psiPoint red ⟨n,hi⟩
    finrank K (LinearMap.id - localAd n).range = D ∧
    finrank K (G.model.ad x.val).range = D :=
  (e.geometry hn hi (x := psiPoint red ⟨n,hi⟩) (by rw [expPoint_psiPoint])).2.2.2.2.2.2

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem nonidentity (hw : w ≠ LinearEquiv.refl ℤ F.P)
    (hn : F.Implements n w.toLinearMap) : n ≠ 1 := by
  rintro rfl
  exact hw (LinearEquiv.ext fun z => DFunLike.congr_fun (hn.unique Implements.one) z)

variable {l s : F.P ≃ₗ[ℤ] F.P} {p q r : G.Point K}

theorem ranks (red : G.Reductive) (sc : SimplyConnected ht)
    (hl : ∀ i, l i = d.rootReflection (rt ht 3 2) i)
    (hs : ∀ i, s i = d.rootReflection (rt ht 2 1) i)
    (hp : F.Implements p l.toLinearMap) (hp' : p^2 = 1)
    (hq : F.Implements q s.toLinearMap) (hq' : q^2 = 1)
    (hr : F.Implements r d.w₀.toLinearMap) (hr' : r^2 = 1) :
    let D := fun (n : G.Point K) (hi : n^2 = 1) =>
      finrank K (LinearMap.id - localAd n).range = 6 ∧
      finrank K (G.model.ad (psiPoint red ⟨n,hi⟩).val).range = 6
    p ≠ 1 ∧ q ≠ 1 ∧ r ≠ 1 ∧ D p hp' ∧ D q hq' ∧ D r hr' := by
  obtain ⟨u,hu,_,e⟩ := long_row.{0} ht red sc
  obtain ⟨v,hv,_,f⟩ := short_row.{0} ht red sc
  have he : u = l := LinearEquiv.ext fun i => (hu i).trans (hl i).symm
  have hf : v = s := LinearEquiv.ext fun i => (hv i).trans (hs i).symm
  subst u v
  obtain ⟨h₁,h₂,h₃,_⟩ := different ht red sc hl hs
  exact ⟨nonidentity h₁ hp,nonidentity h₂ hq,nonidentity h₃ hr,e.D_y hp hp',f.D_y hq hq',
    (longest_row.{0} ht red sc).2.D_y hr hr'⟩

end PhaseTwo.ManuscriptTable.GTwo
