import EveSpinCriterion

/-! The ordered comparison on the actual subgroup moving_group J g.
All assertions use the same flag, normalizer and change of coordinates. -/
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
open _root_.PhaseTwo.DerivedCover
variable [IsAlgClosed K] [Algebra.FiniteType K A]

/-- The flag and data on the moving subgroup are supplied here as conclusions.
The uniqueness assertions concern parameters for that fixed moving datum. -/
structure Realized (π : G.Hom (special K n alt)) (red : G.Reductive) (d : J.Data)
    (g : G.Point K) (w : J.P ≃ₗ[ℤ] J.P) (u : Fin n → J.P) (r : ℕ) (o : Bool) : Prop where
  based : Based alt d u
  cell : WedgeCell π red J g w r o
  dimension : Dimensions red d w g n r alt
  rank : (blocks K alt o (indices n r)).rank = r
  opposite : ∀ z : Null G, project π z.val = blocks K alt (!o) (indices n r) →
    z.val ∈ subgroupLie J.plus ∧ ¬ OpenAt J (expPoint red z).val ∧
      OpenCell J (expPoint red z).val g
  moving :
    let H := moving_group J g
    let j := Hull.incl H
    (Hull.scheme H).Reductive ∧ IsLevi j ∧
    ∃ (hm : g ∈ H) (JL : (Hull.scheme H).Flag) (dL : JL.Data) (e : JL.P ≃ₗ[ℤ] J.P),
      RootPosition d j dL e w ∧ JL.plus.map (j.point (R := K)) = J.plus ⊓ H ∧
      JL.Implements (Hull.member H hm) dL.w₀.toLinearMap ∧
      levi_cascade dL e = rootsOfBlocks u (indices n r) ∧ dL.cascade.card = r ∧
      ∃ p : dL.CascadeParameters, p.Formulas ∧ p.n = Hull.member H hm ∧
        (∀ q : dL.CascadeParameters,
          (q = p ↔ j.point q.n = g) ∧
          (q = p ↔ Normalized π j o (alongLevi e u) q) ∧
          (q = p ↔ project π (j.tangent q.X) = blocks K alt o (indices n r))) ∧
        ∀ x : Null G, project π x.val = blocks K alt o (indices n r) → j.tangent p.X = x.val

theorem Slots.realized (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (a : Axis π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hg : Swaps r (toMatrix (π.point g)))
    (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) :
    Realized π red d g w u r o := by
  have hs := h.signs hg hw
  refine ⟨hb,h.wedge_cell red hπ hl hr he h₂ hb hg hw hi,
    h.dimensions red hπ hl hr he h₂ hb hs hw hi,
    (rank_eq (reference_blocks K hl hr he o)).symm.trans (reference_rank K hl hr he),
    fun _ hx => h.wrong_slot red hπ hl hr he h₂ hb hg hw hi hx,?_⟩
  intro H j
  obtain ⟨redL,hι,_,hm,JL,dL,e,hp,hL⟩ := moving_data red d hw hi
  have hB := levi_borel red redL hp
  have hclosed : G.Closed (H : Set (G.Point K)) := neutral_closed (Hull.centralizer_closed _)
  have heq : JL.plus.map (j.point (R := K)) = J.plus ⊓ H :=
    hB.trans (congrArg (J.plus ⊓ ·) (Hull.rational H hclosed))
  obtain ⟨hc,hr'⟩ := h.levi_cascade h₂ hb hs hr he redL hp
  obtain ⟨p,hf,hu⟩ := h.unique_pair red hπ a hl hr he h₂ hb hg hw redL hι hp
  refine ⟨redL,hι,hm,JL,dL,e,hp,heq,hL,hc,hr',p,hf,
    Hull.point_inj H (((hu p).1.mp rfl).trans (Hull.incl_member H hm).symm),hu,?_⟩
  intro x hx
  let z := lieImage j ⟨p.X,(p.manuscript redL).2.1⟩
  exact null_ext red hπ z.property x.property (((hu p).2.2.mp rfl).trans hx.symm)

variable {a : Axis π} {E : Identification a}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

theorem SignedAt.realized (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (hb : Based alt d (weights c k)) :
    Realized π red d g w (weights c k) r false := by
  obtain ⟨h,h₂,_⟩ := q.coordinates
  obtain ⟨_,_,_,hg,hi,hw,_⟩ := q
  exact h.realized red hπ a hl hr he h₂ hb hg hw hi

theorem SignedAt.choose_flag (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∃ d' : D.Data, SignedAt E r D d' g w c k y ∧ Realized π red d' g w (weights c k) r false := by
  obtain ⟨B,C,hB,hC,hBC,d',q',hb,_⟩ := q.ordered red hπ hl hr he
  exact ⟨B,C,hB,hC,hBC,d',q',q'.realized red hπ hl hr he hb⟩

/-- All signed clauses, exact cascade choices and the open cell together. -/
theorem signed_exact (E : Identification a) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ J d g w c k y, SignedAt E r J d g w c k y ∧ Realized π red d g w (weights c k) r false := by
  obtain ⟨J,d,g,w,c,k,y,q,hb,_⟩ := signed_wedge E red hπ hl hr he
  exact ⟨J,d,g,w,c,k,y,q,q.realized red hπ hl hr he hb⟩

#print axioms Slots.realized
#print axioms SignedAt.realized
#print axioms SignedAt.choose_flag
#print axioms signed_exact
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
