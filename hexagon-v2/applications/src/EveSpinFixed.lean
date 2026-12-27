import EveSpinSupport

/-! Decide literal agreement for an arbitrary fixed chamber, keeping the
same torus, g and w. The test is equality of signed sets of cascade roots. -/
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

/- Conjugating all Gauss pairs by one torus element amounts to the
indicated inverse character scalings. -/
omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B₀] [IsAlgClosed K] in
theorem shift_product (p : d.CascadeParameters) (t : TorusPoints K J.rank) :
    ∃ q : d.CascadeParameters, q.n = J.T.τ t * p.n * (J.T.τ t)⁻¹ := by
  let q : d.CascadeParameters := ⟨fun i => Root.rescale (p.root i) (character i.val t)⁻¹⟩
  refine ⟨q,?_⟩
  change q.n = MulAut.conj (J.T.τ t) p.n
  rw [CascadeParameters.n,CascadeParameters.n,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  exact ((p.root i).conjugate_n t).symm

theorem prescribed_product (red : G.Reductive) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w) :
    ∃! p : dL.CascadeParameters, ι.point p.n = g := by
  obtain ⟨p⟩ := dL.cascadeParameters_exist redL
  have hm : (ι.point p.n : G.Point K)^2 = 1 := by rw [← map_pow,(p.manuscript redL).1,map_one]
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := conjugate_lifts_by_torus red d hw (hp.implements redL p) hi
    ((invol_iff _).mp hm)
  obtain ⟨s,rfl⟩ := Matches.onto e t
  obtain ⟨q,hq⟩ := shift_product p s
  have he : ι.point q.n = g := by rw [hq,map_mul,map_mul,map_inv,hp.matches,ht]
  exact ⟨q,he,fun z hz => parameters_of_product redL (hι.1.injective (hz.trans he.symm))⟩

private theorem normalize_components (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hp : RootPosition d ι dL e w) (x : G.lie)
    (h : ∀ i : dL.cascade, d.weightProj (-(e i.val)) x ≠ 0 ∧
      Blade u o (e i.val) (project π (d.weightProj (-(e i.val)) x))) :
    ∃ p : dL.CascadeParameters, Normalized π ι o (alongLevi e u) p := by
  obtain ⟨p⟩ := dL.cascadeParameters_exist redL
  obtain ⟨rank,_⟩ := root_structure K G red J d
  have scale (i : dL.cascade) : ∃ t : Kˣ,
      (t : K) • ι.tangent (p.E i) = d.weightProj (-(e i.val)) x := by
    have ha := ((hp.positive _).mp (dL.recursion.subset i.property)).1
    have hb := (p.negative redL) i
    have hw := embedded_weight hp.matches hb.2
    rw [map_neg] at hw
    have hn : ι.tangent (p.E i) ≠ 0 :=
      fun h => hb.1 (ι.inj_tangent hι.1 (h.trans (map_zero _).symm))
    obtain ⟨t,ht⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp ha).1) hw hn
      (d.weightProj_weight (-(e i.val)) x)
    have ht' : t ≠ 0 := fun he => (h i).1 (by rw [ht,he,zero_smul])
    exact ⟨Units.mk0 t ht',ht.symm⟩
  choose t ht using scale
  refine ⟨⟨fun i => Root.rescale (p.root i) (t i)⟩,fun i => ?_⟩
  change Blade _ _ _ (project π (ι.tangent (Root.rescale (p.root i) (t i)).minus.vector))
  rw [rescale_minus,map_smul,show (t i : K) • ι.tangent (p.root i).minus.vector = _ from ht i]
  exact (h i).2.pull e

theorem Slots.fixed_iff (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (a : Axis π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w)
    (q : dL.CascadeParameters) :
    project π (ι.tangent q.X) = blocks K alt o (indices n r) ↔
      ι.point q.n = g ∧ _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r) := by
  have cas (hc : _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r)) :
      dL.cascade = rootsOfBlocks (alongLevi e u) (indices n r) := by
    apply Finset.map_injective e.toEquiv.toEmbedding
    rw [map_rootsOfBlocks]
    exact hc
  have align (hc : _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r)) :
      ∃ p : dL.CascadeParameters, Normalized π ι o (alongLevi e u) p ∧ ι.point p.n = g ∧
        project π (ι.tangent p.X) = blocks K alt o (indices n r) := by
    obtain ⟨x,hx,-⟩ := lift_blocks red hπ hl hr he o
    have hv (i : dL.cascade) : d.weightProj (-(e i.val)) x.val ≠ 0 ∧
        Blade u o (e i.val) (project π (d.weightProj (-(e i.val)) x.val)) := by
      have hmem : e i.val ∈ rootsOfBlocks u (indices n r) := by
        rw [← hc]
        exact Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩
      have hs := h.support red hπ hl hr he h₂ hg hw hi d hx (e i.val)
      exact ⟨hs.1.mpr hmem,hs.2 hmem⟩
    obtain ⟨p,hn⟩ := normalize_components red redL hι hp x.val hv
    have eq := cas hc
    exact ⟨p,hn,hn.product h h₂ a hg redL hp eq hr he,hn.matrix (h₂.pull e) eq hr he⟩
  constructor
  · intro hx
    have hc := h.necessary red hπ hl hr he h₂ hg hw hi redL hι hp q hx
    obtain ⟨p,hv,_,hm⟩ := align hc
    have hu := hv.of_equal_matrix red hπ redL hι (hx.trans hm.symm)
    exact ⟨hu.product h h₂ a hg redL hp (cas hc) hr he,hc⟩
  rintro ⟨hn,hc⟩
  obtain ⟨p,_,hp',hm⟩ := align hc
  rw [parameters_of_product redL (hι.1.injective (hn.trans hp'.symm)),hm]

#print axioms shift_product
#print axioms prescribed_product
#print axioms Slots.fixed_iff
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
