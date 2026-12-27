import EveSpinFamilies

/-! The pointwise orientation cannot be dropped. The opposite blade sum is
in the positive Borel Lie algebra, whereas the aligned sum has a nonzero
negative weight component. Both still have the same open cell as a class. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}
open CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B₀] {g : G.Point K}

theorem opposite_weights (red : G.Reductive) (redL : L.Reductive)
    (hp : RootPosition d ι dL e w) (hw : J.Implements g w.toLinearMap)
    (p : dL.CascadeParameters) (hne : ι.tangent p.X ≠ 0) :
    ι.tangent p.X ∉ subgroupLie J.plus ∧ localAd g (ι.tangent p.X) ∈ subgroupLie J.plus := by
  obtain ⟨rank,_⟩ := root_structure K G red J d
  have hpos (i : dL.cascade) := (hp.positive _).mp (dL.recursion.subset i.property)
  have hneg (i : dL.cascade) : J.T.Weight (-(e i.val)) (ι.tangent (p.E i)) := by
    rw [← map_neg]
    exact embedded_weight hp.matches ((p.negative redL) i).2
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := d.significant_proj hne
    have hit : ∃ i : dL.cascade, a = -(e i.val) := by
      by_contra! no
      apply ha
      rw [CascadeParameters.X,map_sum,map_sum]
      exact Finset.sum_eq_zero (fun i _ => d.weightProj_other (no i) (hneg i))
    obtain ⟨i,rfl⟩ := hit
    have hi := (hpos i).1
    exact rank.support.signed.asymmetric hi ((d.positive _).mpr
      ⟨neg_ne_zero.mpr ((d.positive _).mp hi).1,_,d.weightProj_subgroup J.torus_plus hx _,
        ha,d.weightProj_weight _ _⟩)
  rw [CascadeParameters.X,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  have hg := hw.adjoint (hneg i)
  change J.T.Weight (w (-(e i.val))) _ at hg
  rw [map_neg,(hpos i).2,neg_neg] at hg
  obtain ⟨hn,x,hx,hx',hxw⟩ := (d.positive _).mp (hpos i).1
  obtain ⟨c,hc⟩ := rank.spans hn hxw hx' hg
  rw [hc]
  exact Submodule.smul_mem _ _ hx

variable {u : Fin n → J.P}

theorem Slots.opposite (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hs : Prefix u r w) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g)
    {x : Null G} (hx : project π x.val = blocks K alt o (indices n r)) :
    x.val ∉ subgroupLie J.plus ∧ (tr x g).val ∈ subgroupLie J.plus ∧
      ¬ OpenAt J (expPoint red (tr x g)).val := by
  obtain ⟨redL,hι,_,_,JL,dL,e,hp,_⟩ := moving_data red d hw hi
  obtain ⟨p,_,hp'⟩ := h.cascade_matrix red hπ hl hr he h₂ hb hs redL hι hp
  let H := moving_group J g
  let z := lieImage (Hull.incl H) ⟨p.X,(p.manuscript redL).2.1⟩
  have hz : x = z := Subtype.ext (null_ext red hπ x.property z.property (hx.trans hp'.symm))
  have hne : z.val ≠ 0 := by
    intro e
    have rank := (rank_eq (reference_blocks K hl hr he o)).symm.trans (reference_rank K hl hr he)
    rw [← hx,hz,e,map_zero,Matrix.rank_zero] at rank
    omega
  have hd : x.val ∉ subgroupLie J.plus ∧ (tr x g).val ∈ subgroupLie J.plus := by
    rw [hz]
    exact opposite_weights red redL hp hw p hne
  refine ⟨hd.1,hd.2,fun ho => ?_⟩
  have hx' := (h.aligned red hπ hl hr he h₂ hb hs hw hi x hx).2.1
  have hc : IsConj (expPoint red x).val (expPoint red (tr x g)).val :=
    isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩
  obtain ⟨b,hb',he'⟩ := open_conjugate red hc.symm ho hx'
  have hh : tr (tr x g) b = x := by
    apply (expEquiv red).injective
    exact Subtype.ext ((expPoint_equivariant red b (tr x g)).trans he')
  exact hd.1 (hh ▸ (show (tr (tr x g) b).val ∈ subgroupLie J.plus from subgroupLie_ad hd.2 hb'))

theorem Slots.wrong_slot (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hg : Swaps r (toMatrix (π.point g)))
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g)
    {y : Null G} (hy : project π y.val = blocks K alt (!o) (indices n r)) :
    y.val ∈ subgroupLie J.plus ∧ ¬ OpenAt J (expPoint red y).val ∧
      OpenCell J (expPoint red y).val g := by
  obtain ⟨x,hx,-⟩ := lift_blocks red hπ hl hr he o
  have hz := (swap_lift red hπ hg hx hy).1
  have hp := (h.opposite red hπ hl hr he h₂ hb (h.signs hg hw) hw hi hx).2
  rw [hz] at hp
  exact ⟨hp.1,hp.2,(h.cell_iff red hπ hl hr he h₂ hg hw hi d y (!o) hy).mpr
    (hb.signs (h.signs hg hw))⟩

theorem vector_printed (M : Orthogonal.Vector d n alt) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (x : Null G)
    (hx : project (projection M.red M.family) x.val = printed K n r alt) :
    x.val ∈ subgroupLie J.plus ∧ ¬ OpenAt J (expPoint M.red x).val ∧
      ∃ (g : G.Point K) (w : J.P ≃ₗ[ℤ] J.P),
        Swaps r (toMatrix ((projection M.red M.family).point g)) ∧
        J.Implements g w.toLinearMap ∧ OpenAt J g ∧ OpenCell J (expPoint M.red x).val g ∧
        OpenAt J (expPoint M.red (tr x g)).val := by
  obtain ⟨g,w,hg,hi,hw,_,_,_,hc,_⟩ := vector_wedge M hl hr he
  obtain ⟨hp,hn,ho⟩ := (vector_slots M).wrong_slot M.red (vector_cover M).isogeny
    hl hr he (vector_axes M) (vector_based M) hg hw hi hx
  obtain ⟨z,hz,-⟩ := hc.lifts true
  rw [← (hc.reversal x z hx hz).1] at hz
  exact ⟨hp,hn,g,w,hg,hw,hc.atLift,ho,(hc.ordered _ hz).1⟩

#print axioms opposite_weights
#print axioms Slots.opposite
#print axioms Slots.wrong_slot
#print axioms vector_printed
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
