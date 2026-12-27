import PhaseTwo.ManuscriptOrdinaryLines
import PhaseTwo.DOrbit

/-!
# Ordinary orbit normalizations, Proposition 10.1 and Corollary 10.2

This file treats the filtration, retraction, strong regularity and highest
lines. The obstruction on the Lie side is the coroot independence test
on the moving Levi. No canonical module assertion is used here.
-/
namespace PhaseTwo.ManuscriptOrdinary
noncomputable section
universe u
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Splitting CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open CharTwo.FamilyFields CharTwo.Vertex.FRegular PhaseTwo.Clauses
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open _root_.PhaseTwo.Criteria
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

theorem split_at (s : G.Smooth) {X : G.AlgebraAction B} {x : B →ₐ[K] K}
    (hb : X.OrbitBounds x (AlgHom.id K X.firstInvariants))
    {J : Subgroup (G.Point K)} {L : Submodule K G.lie}
    (hj : J = X.stabilizer x) (q : FieldProjection J L) :
    Nonempty (SplitAlgebra (firstUntwist X s) (stationaryAction s J L)) := by
  subst J
  refine ⟨q.asSplit s (hb.rootEquiv s) ?_⟩
  exact X.orbitRoot_act x (AlgHom.id K X.firstInvariants) s
    (firstAction X s) (first_factors X s) (first_equivariant X s)

theorem cone_retraction (red : G.Reductive) (d : F.Data) (x : Null G) :
    Nonempty (SplitAlgebra (firstUntwist (closureAction red.smooth x.property) red.smooth)
      (orbit_normal_action red x)) := by
  obtain ⟨q⟩ := orbit_projection red d x
  exact split_at red.smooth ((cone_model red.smooth x.property).bounds red.smooth
    (cone_full red x)) (stabilizer_close red x) q

structure Ordinary (s : G.Smooth) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (X : G.AlgebraAction B) (Y : G.AlgebraAction C) (i : B →ₐ[K] C) : Prop where
  normalization : Normalizes X Y i
  good : ∃ H : d.GoodFiltration Y, StrictToEnd H ∧ H.Rational (G.separating_of_smooth s)
  summand : ∃ r : SplitAlgebra (firstUntwist X s) Y,
    Y.Equivariant (firstUntwist X s) r.incl ∧ (firstUntwist X s).rep.Intertwines Y.rep r.proj
  strong : StronglyFRegular C
  tight : TightRegular.{u} C
  weights : Weights Y d w

theorem assemble (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    {X : G.AlgebraAction B} {i : B →ₐ[K] orbit_normal red x}
    (hi : Normalizes X (orbit_normal_action red x) i)
    (h : Nonempty (SplitAlgebra (firstUntwist X red.smooth) (orbit_normal_action red x))) :
    Ordinary.{u} red.smooth d w X (orbit_normal_action red x) i := by
  obtain ⟨r⟩ := h
  have sep := G.separating_of_smooth red.smooth
  exact ⟨hi,(strict_good_iff sep).mp ⟨(orbit_normal_good red x d).choose⟩,
    ⟨r,r.equivariant sep,r.intertwines sep⟩,orbit_normal_strong red x,orbit_normal_tight red x,
    ordinary_weights red d x hn ho⟩

theorem group_ordinary (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    Ordinary.{u} red.smooth d w (groupAction red x) (orbit_normal_action red x)
      (group_inclusion red x) :=
  assemble red d x hn ho (group_normalization red x) (orbit_normal_split red x)

theorem lie_ordinary (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      (GoodNormalization d (closureAction red.smooth x.property) ↔ CascadeCorootsMod2Indep redL) ∧
      (GoodIntermediate d (closureAction red.smooth x.property) ↔ CascadeCorootsMod2Indep redL) ∧
      (CascadeCorootsMod2Indep redL → ∃ i : Coord x.property →ₐ[K] orbit_normal red x,
        Ordinary.{u} red.smooth d w (closureAction red.smooth x.property)
          (orbit_normal_action red x) i) := by
  obtain ⟨r,h,_,hp,hc,_⟩ := at_open_cell red d x hn ho
  refine ⟨r,h,hp,(orbit_good_iff red x d).trans hc,(orbit_intermediate_iff red x d).trans hc,?_⟩
  intro ha
  obtain ⟨i,hi,_⟩ := common_orbit_normalization red x (hc.mpr ha)
  exact ⟨i,assemble red d x hn ho hi (cone_retraction red d x)⟩

end
end PhaseTwo.ManuscriptOrdinary
