import PhaseTwo.ManuscriptOrbitQuotient

/-!
# Proposition 8.7 at the two representatives of Proposition 8.5

The homogeneous quotient by T_J uses the very same pointed fiber
as the quotient by the reduced stabilizer. The projection out of
B_y^L is the restriction of the projection out of C_y.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open CharTwo.OrbitOpen Module

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

universe v
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P} {red : G.Reductive} {x : Null G}

section Row
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {z : C →ₐ[K] K} {D f : ℕ}

structure Degrees (red : G.Reductive) (d : F.Data) (J : Finset F.P) (n : G.Point K) (D f : ℕ)
    (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (z : C →ₐ[K] K) : Prop where
  cover : Cover red F D f X y Y z
  borel : BorelFactor F n (X.schemeStabilizer y) (X.stabilizer y) (upperOn d J)
  fixed : fixed_torus F n = torusOn d J
  quotient : Homogeneous (inside (movingStab F n (Y.schemeStabilizer z)) (closed (torusOn d J)))
    (restrictMap (cover.row.fiberOver red) moving_le)

theorem degrees_of_factor (h : Cover red F D f X y Y z)
    (hf : BorelFactor F n (X.schemeStabilizer y) (X.stabilizer y) (upperOn d J))
    (ht : fixed_torus F n = torusOn d J) (hr : Retracts F.plus (fixed_torus F n)) :
    Degrees red d J n D f X y Y z := by
  let := red.domain
  have hv : ((Y.coverAction z red.smooth).schemeStabilizer (Y.coverPoint z)).ideal =
      (closed (X.stabilizer y)).ideal := by
    rw [h.row.cover_stabilizer_radical red.smooth,h.stabilizer,X.stabilizer_radical]
    rfl
  rw [← h.stabilizer] at hf
  refine ⟨h,by rw [← h.stabilizer]; exact hf,ht,?_⟩
  rw [← ht]
  exact restrict_quotient h.geometry.fiber hv hf hr

end Row

theorem proposition8_7 (hj : OppositionStable d J)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x))
    (hc : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧
    ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl H) dL e w ∧
      ∀ r : dL.CascadeParameters,
        let y := lieImage (Hull.incl H) ⟨r.X,(r.manuscript redL).2.1⟩
        let t := psiPoint red ⟨n,hi⟩
        letI := Multiplicity.lie_finite red y
        letI := Multiplicity.group_finite red t
        Degrees red d J n (D_J d J) (f_w w) (G.coneAction red.smooth)
          (coneEval y.val y.property) (lieAct red y) (atRep y.property) ∧
        Degrees red d J n (D_J d J) (f_w w) (G.involutionAction red.smooth)
          (involutionEval n hi) (groupAction red t) (groupPoint red t) := by
  intro H
  obtain ⟨redL,hι,_,_,FL,dL,e,h,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  refine ⟨redL,hι,FL,dL,e,h,?_⟩
  intro r y t
  let := Multiplicity.lie_finite red y
  let := Multiplicity.group_finite red t
  have hs (a : F.P) (ha : a ∈ d.roots) := CReview.fixed_iff_subsystem hj hx hc ho hn ha
  have ht := torus_on hn hi (CReview.anti_eq_faceLattice hj hx hc ho hn)
  have hr := retracts_fixed red d hn hi
  obtain ⟨D,hl,hg,fl,fg⟩ := paired_factors red redL hι h hn hi ho hs
    (fun v => (Hull.tangent H).le ⟨v,rfl⟩) r
  have hw := (open_label red d hi hn (open_cell_self ho)).1
  obtain ⟨_,_,hd⟩ := CReview.counts hj hx hc ho hn
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have he : atE red t = involutionEval n hi :=
    congrArg G.involutionPoints.symm (expPoint_psiPoint red ⟨n,hi⟩)
  have hD : D = D_J d J := by
    rw [← hg.rank,Multiplicity.model_rank (group_model red t),he,
      involution_orbitDifferential_rank red.smooth rank hw.involutive hw.signed_mem hn hi,
      Nat.add_assoc,f_w_add_a_w w hw.involutive,hd]
  subst D
  exact ⟨degrees_of_factor hl fl ht hr,degrees_of_factor hg fg ht hr⟩

end PhaseTwo.ManuscriptOrbit
