import EveSpinLevi

/-! With fixed moving data, requiring the standard product to be the
given signed lift or requiring the displayed matrix makes exactly the
same choice, even at the level of the Gauss parameters. -/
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
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector

omit [CharP K 2] in
private theorem parameter_eq {a : J.P} {p q : J.Parameter a}
    (he : ∀ t, p.u t = q.u t) : p = q := by
  have h := funext he
  cases p
  cases q
  cases h
  rfl

omit [CharP K 2] in
private theorem root_eq {a : J.P} {p q : d.Root a}
    (hp : ∀ t, p.plus.u t = q.plus.u t) (hm : ∀ t, p.minus.u t = q.minus.u t)
    (hn : p.n = q.n) : p = q := by
  have he := parameter_eq hp
  have hf := parameter_eq hm
  cases p
  cases q
  cases he
  cases hf
  cases hn
  rfl

variable [IsAlgClosed K] [Algebra.FiniteType K A]

private theorem compatible (red : G.Reductive) (p : d.CascadeParameters) (i : d.cascade) :
    Root.NCompatible p.n (p.root i) := by
  obtain ⟨q,hq,he⟩ := p.extend red
  rw [← (p.realizes he).1,← he]
  exact member_n_compatible q (hq.support.strong q) i

theorem parameters_of_product (red : G.Reductive) {p q : d.CascadeParameters}
    (he : p.n = q.n) : p = q := by
  obtain ⟨rank,hn⟩ := root_structure K G red J d
  have eq : p.root = q.root := by
    funext i
    have hh := compatible red p i
    rw [he] at hh
    obtain ⟨h₁,h₂,h₃⟩ := Root.n_compatible_unique rank.support hn rank
      (d.recursion.subset i.property) (compatible red q i) hh
    exact root_eq h₁ h₂ h₃
  cases p
  cases q
  cases eq
  rfl

theorem negative_component (red : G.Reductive) (p : d.CascadeParameters) (i : d.cascade) :
    d.weightProj (-i.val) p.X = p.E i := by
  rw [CascadeParameters.X,map_sum,Finset.sum_eq_single i]
  · exact d.weightProj_same ((p.negative red) i).2
  · intro j _ h
    exact d.weightProj_other (fun he => h (Subtype.ext (neg_injective he).symm))
      ((p.negative red) j).2
  exact fun h => (h (Finset.mem_univ _)).elim

variable [Algebra.FiniteType K B₀]

theorem Normalized.of_equal_matrix (red : G.Reductive) (hπ : CentralIsogeny π)
    (redL : L.Reductive) (hι : IsLevi ι) {v : Fin n → JL.P} {p q : dL.CascadeParameters}
    (hp : Normalized π ι o v p)
    (he : project π (ι.tangent q.X) = project π (ι.tangent p.X)) :
    Normalized π ι o v q := by
  let x := lieImage ι ⟨q.X,(q.manuscript redL).2.1⟩
  let y := lieImage ι ⟨p.X,(p.manuscript redL).2.1⟩
  have eq : q.X = p.X :=
    ι.inj_tangent hι.1 (null_ext red hπ x.property y.property he)
  intro i
  rw [← negative_component redL q i,eq,negative_component redL]
  exact hp i

theorem Slots.unique_pair (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (a : Axis π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w) :
    ∃ p : dL.CascadeParameters, p.Formulas ∧
      ∀ q : dL.CascadeParameters,
        (q = p ↔ ι.point q.n = g) ∧
        (q = p ↔ Normalized π ι o (alongLevi e u) q) ∧
        (q = p ↔ project π (ι.tangent q.X) = blocks K alt o (indices n r)) := by
  obtain ⟨_,p,hp',hn,hx⟩ := h.cascade_pair red hπ a hl hr he h₂ hb hg hw redL hι hp
  have hc := h.cascade h₂ hb (h.signs hg hw) hr he redL hp
  have H (q : dL.CascadeParameters) (hqn : ι.point q.n = g) : q = p :=
    parameters_of_product redL (hι.1.injective (hqn.trans hn.symm))
  have norm (q : dL.CascadeParameters) (hq : Normalized π ι o (alongLevi e u) q) : q = p :=
    H q (hq.product h h₂ a hg redL hp hc hr he)
  refine ⟨p,p.formulas redL,fun q =>
    ⟨⟨fun eq => eq.symm ▸ hn,H q⟩,⟨fun eq => eq.symm ▸ hp',norm q⟩,
      ⟨fun eq => eq.symm ▸ hx,fun hm => ?_⟩⟩⟩
  exact norm q (hp'.of_equal_matrix red hπ redL hι (hm.trans hx.symm))

#print axioms parameters_of_product
#print axioms negative_component
#print axioms Normalized.of_equal_matrix
#print axioms Slots.unique_pair
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
