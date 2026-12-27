import EveSpinDimension

/-! The signed support test is performed with the supplied weight
projections, even when their chamber does not have the printed order. -/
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
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable {u : Fin n → J.P} {g : G.Point K}
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B₀]

omit [Algebra.FiniteType K B₀] in
theorem levi_component (d : J.Data) (hm : Matches ι e)
    (p : dL.CascadeParameters) (i : dL.cascade) :
    d.weightProj (-(e i.val)) (ι.tangent p.X) = ι.tangent (p.E i) := by
  have hw (j : dL.cascade) : J.T.Weight (-(e j.val)) (ι.tangent (p.E j)) := by
    rw [← map_neg]
    exact embedded_weight hm (p.root j).minus.vector_weight
  rw [CascadeParameters.X,map_sum,map_sum,Finset.sum_eq_single i]
  · exact d.weightProj_same (hw i)
  · intro j _ h
    exact d.weightProj_other
      (fun he => h (Subtype.ext (e.injective (neg_injective he)).symm)) (hw j)
  exact fun h => (h (Finset.mem_univ _)).elim

theorem levi_support (d : J.Data) (redL : L.Reductive) (hι : IsLevi ι)
    (hm : Matches ι e) (p : dL.CascadeParameters) (a : J.P) :
    d.weightProj (-a) (ι.tangent p.X) ≠ 0 ↔ a ∈ levi_cascade dL e := by
  rw [levi_cascade,Finset.mem_map]
  constructor
  · intro hn
    by_contra hg
    apply hn
    rw [CascadeParameters.X,map_sum,map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h : J.T.Weight (-(e i.val)) (ι.tangent (p.E i)) := by
      rw [← map_neg]
      exact embedded_weight hm ((p.negative redL) i).2
    exact d.weightProj_other (fun he => hg ⟨i.val,i.property,(neg_injective he).symm⟩) h
  rintro ⟨i,hi,rfl⟩
  change d.weightProj (-(e i)) (ι.tangent p.X) ≠ 0
  rw [levi_component d hm p ⟨i,hi⟩]
  exact fun he => ((p.negative redL) ⟨i,hi⟩).1
    (ι.inj_tangent hι.1 (he.trans (map_zero _).symm))

omit [Algebra.FiniteType K B₀] in
theorem Slots.support (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g)
    (d : J.Data) {x : Null G} (hx : project π x.val = blocks K alt o (indices n r))
    (a : J.P) :
    (d.weightProj (-a) x.val ≠ 0 ↔ a ∈ rootsOfBlocks u (indices n r)) ∧
      (a ∈ rootsOfBlocks u (indices n r) → Blade u o a (project π (d.weightProj (-a) x.val))) := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  obtain ⟨B,C,hB,hC,hBC,hb⟩ := h.chamber red hπ hn hd J.maximal h₂
  let D := onTorus J.T J.maximal hB hC hBC
  obtain ⟨d'⟩ := D.data_exists red
  obtain ⟨redL,hι,_,_,JL,dL,e,hp,-⟩ := moving_data red d' (w := w) hw hi
  have hs := h.signs hg hw
  obtain ⟨p,hv,hm⟩ := Slots.cascade_matrix (J := D) h red hπ hl hr he h₂ (hb d') hs redL hι hp
  have hc := (Slots.levi_cascade (J := D) h h₂ (hb d') hs hr he redL hp).1
  let ι' := Hull.incl (moving_group D g)
  let z := lieImage ι' ⟨p.X,(p.manuscript redL).2.1⟩
  have heq : x.val = ι'.tangent p.X := null_ext red hπ x.property z.property (hx.trans hm.symm)
  have match' : Matches (FG := J) ι' e := hp.matches
  have hc' : _root_.PhaseTwo.Rep.levi_cascade (F := J) dL e = rootsOfBlocks u (indices n r) := hc
  rw [heq,← hc']
  refine ⟨levi_support d redL hι match' p a,?_⟩
  intro ha
  obtain ⟨i,hj,rfl⟩ := Finset.mem_map.mp ha
  change Blade u o (e i) (project π (d.weightProj (-(e i)) (ι'.tangent p.X)))
  exact (congrArg (fun v => Blade u o (e i) (project π v))
    (levi_component d match' p ⟨i,hj⟩)).mpr ((hv ⟨i,hj⟩).image e)

theorem Slots.necessary (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w)
    (p : dL.CascadeParameters)
    (hx : project π (ι.tangent p.X) = blocks K alt o (indices n r)) :
    _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r) := by
  let x := lieImage ι ⟨p.X,(p.manuscript redL).2.1⟩
  ext a
  exact (levi_support d redL hι hp.matches p a).symm.trans
    (h.support red hπ hl hr he h₂ hg hw hi d (x := x) hx a).1

#print axioms levi_component
#print axioms levi_support
#print axioms Slots.support
#print axioms Slots.necessary
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
