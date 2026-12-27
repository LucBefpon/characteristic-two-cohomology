import PhaseTwo.ManuscriptOrbitRepresentatives

/-! # Proposition 8.5, with any involutive lift and any moving cascade -/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

universe v
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P} {red : G.Reductive} {x : Null G}

structure GroupRepresentative (red : G.Reductive) (d : F.Data) (J : Finset F.P)
    (x : Null G) (n : G.Point K) (hi : n^2 = 1) : Prop where
  orbit : IsConj (expPoint red x).val n
  isOpen : OpenAt F n
  torus : fixed_torus F n = torusOn d J
  borel : ((G.involutionAction red.smooth).schemeStabilizer (involutionEval n hi)).ideal.radical ⊔
    Hull.ideal F.plus = Hull.ideal (torusOn d J ⊔ upperOn d J)
  connected : G.Connected ((G.involutionAction red.smooth).stabilizer
    (involutionEval n hi) : Set (G.Point K))
  chain : Orbit.Chain (groupAction red (psiPoint red ⟨n,hi⟩))
    (groupPoint red (psiPoint red ⟨n,hi⟩))

structure LieRepresentative (red : G.Reductive) (d : F.Data) (J : Finset F.P)
    (x y : Null G) : Prop where
  orbit : IsConj (expPoint red x).val (expPoint red y).val
  isOpen : ∃ a : Coord y.property, a ≠ 0 ∧ ∀ p : Coord y.property →ₐ[K] K, p a ≠ 0 →
    ∃ b ∈ F.plus, p = b.eval.comp ((closureAction red.smooth y.property).orbitAt
      (atRep y.property))
  borel : ((G.coneAction red.smooth).schemeStabilizer (coneEval y.val y.property)).ideal.radical ⊔
    Hull.ideal F.plus = Hull.ideal (torusOn d J ⊔ upperOn d J)
  connected : G.Connected ((G.coneAction red.smooth).stabilizer
    (coneEval y.val y.property) : Set (G.Point K))
  chain : Orbit.Chain (closureAction red.smooth y.property) (atRep y.property)

theorem representatives_at (hj : OppositionStable d J)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x))
    (hc : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    GroupRepresentative red d J x n hi ∧
      let H := moving_group F n
      ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧
      ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w ∧
        (∀ i ∈ face d J, e.symm i ∈ dL.Λ ∧ dL.degree (e.symm i) = d.degree i) ∧
        (∀ r : dL.CascadeParameters, LieRepresentative red d J x
          (lieImage (Hull.incl H) ⟨r.X,(r.manuscript redL).2.1⟩)) := by
  have hs (a : F.P) (ha : a ∈ d.roots) := CReview.fixed_iff_subsystem hj hx hc ho hn ha
  have ht := torus_on hn hi (CReview.anti_eq_faceLattice hj hx hc ho hn)
  constructor
  · refine ⟨hc,ho,ht,?_,involution_stabilizer_connected red hi,
      (restriction_and_images red _).2.2.2⟩
    rw [← ht]
    exact group_scheme red hn hi ho hs
  intro H
  obtain ⟨redL,hι,_,_,FL,dL,e,h,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  refine ⟨redL,hι,FL,dL,e,h,fun _ hi' => degree_on_face hj hx hc ho hn redL hι h hi',?_⟩
  intro r
  obtain ⟨horb,hop,hsc⟩ := cascade_scheme red redL hι h hn hi ho hs r
  rw [ht] at hsc
  exact ⟨hc.trans horb,cone_open red _ hop,hsc,cone_stabilizer_connected red _,
    (restriction_and_images red _).2.2.1⟩

theorem proposition8_5 (hj : OppositionStable d J)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x)) :
    ∃ h : d.RootSupport,
      let w := wOppFace h hj
      (∀ a ∈ J, w a = a) ∧ antiFixed w = faceLattice d J ∧
      ((torusOn d J ⊔ upperOn d J : Subgroup (G.Point K)) : Set (G.Point K)) =
        (torusOn d J : Set (G.Point K)) * (upperOn d J : Set (G.Point K)) ∧
      (∃ n : G.Point K, F.Implements n w.toLinearMap ∧ n^2 = 1) ∧
      ∀ (n : G.Point K), F.Implements n w.toLinearMap → ∀ hi : n^2 = 1,
        GroupRepresentative red d J x n hi ∧
        let H := moving_group F n
        ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧
        ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
          RootPosition d (Hull.incl H) dL e w ∧
          (∀ i ∈ face d J, e.symm i ∈ dL.Λ ∧ dL.degree (e.symm i) = d.degree i) ∧
          (∀ r : dL.CascadeParameters, LieRepresentative red d J x
            (lieImage (Hull.incl H) ⟨r.X,(r.manuscript redL).2.1⟩)) := by
  obtain ⟨h,_,_,_⟩ := reductive_root_hypotheses d red
  obtain ⟨n,hc,hi,ho,w,hn,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  have he : w = wOppFace h hj := LinearEquiv.ext (CReview.open_action h hj hx hc ho hn)
  subst w
  have hi' := (invol_iff _).mpr hi
  refine ⟨h,?_,CReview.anti_eq_faceLattice hj hx hc ho hn,
    torus_product _ _,⟨n,hn,hi'⟩,?_⟩
  · intro a ha
    have hr := (mem_simpleRoots.mp (hj.1 ha)).1
    exact (CReview.fixed_iff_subsystem hj hx hc ho hn hr).mpr
      (mem_subsystem.mpr ⟨hr,AddSubmonoid.subset_closure ha⟩)
  intro m hm hm'
  obtain ⟨hc',ho'⟩ := open_lift red d hn hi' ho hm hm'
  exact representatives_at hj hx (hc.trans hc') ho' hm hm'

end PhaseTwo.ManuscriptOrbit
