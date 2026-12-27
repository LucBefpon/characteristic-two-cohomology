import EveSpinDisplaced
import EveSpinVector

/-! The two conditions in SignedAt.same_flag have independent content.
Everything takes place at the supplied g, w and torus. -/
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
  {a : Axis π} {E : Identification a}
  {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n} {y : J.Y}

/-- On a proper prefix one can have exact simultaneous p.n and p.X, and
even the B ∩ L match, with neither point open and no such class label. -/
theorem SignedAt.matrix_without_cell (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r < n)
    (he : alt = true → Even r) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      let H := moving_group D g
      let j := Hull.incl H
      ∃ d' : D.Data, SignedAt E r D d' g w c k y ∧ ¬ OpenAt D g ∧
        (∀ z : G.Point K, z^2 = 1 → ¬ OpenCell D z g) ∧
        ∃ (x : Null G) (hm : g ∈ H) (JL : (Hull.scheme H).Flag) (dL : JL.Data)
          (e : JL.P ≃ₗ[ℤ] D.P),
          project π x.val = printed K n r alt ∧ ¬ OpenAt D (expPoint red x).val ∧
          RootPosition d' j dL e w ∧ levi_cascade dL e = rootsOfBlocks (weights c k) (indices n r) ∧
          (∃! p : dL.CascadeParameters, p.n = Hull.member H hm ∧ j.tangent p.X = x.val) ∧
          ∃ b ∈ D.plus ⊓ H, b * (expPoint red x).val * b⁻¹ = g := by
  obtain ⟨h,h₂,hs⟩ := q.coordinates
  obtain ⟨hR,hk,hy,hg,hi,hw,_,_,ht⟩ := q
  obtain ⟨B,C,hB,hC,hBC,hbase⟩ := h.displaced red hπ hl hr he h₂ hs
  let D := onTorus J.T J.maximal hB hC hBC
  let H := moving_group D g
  let j := Hull.incl H
  obtain ⟨d'⟩ := D.data_exists red
  obtain ⟨hpos,t,ht',hne,hwt⟩ := hbase d'
  have no (z : G.Point K) (hz : z^2 = 1) (hc : OpenCell D z g) : False := by
    have hneg := ((open_label red d' hz hw hc).2.2 t ht').resolve_left hne
    exact (d'.index_geometry red).1.signed.asymmetric hwt hneg
  have ng : ¬ OpenAt D g := fun ho => no _ ((invol_iff g).mpr hi) (open_cell_self ho)
  obtain ⟨redL,hι,_,hm,JL,dL,e,hp,_⟩ := moving_data red d' hw hi
  have hc := Slots.restricted (J := D) h h₂ hpos hs hr.le he redL hp
  obtain ⟨p,hn,hu⟩ := prescribed_product (J := D) red hw hi redL hι hp
  have hx := (Slots.fixed_iff (J := D) h red hπ a hl hr.le he h₂ hg hw hi redL hι hp p).mpr ⟨hn,hc⟩
  let x := lieImage j ⟨p.X,(p.manuscript redL).2.1⟩
  obtain ⟨b,⟨hb,hb'⟩,htb⟩ := match_levi red redL hι hp hw ((invol_iff _).mpr hi) p
  have eq : b * (expPoint red x).val * b⁻¹ = g := by
    have hx' : tr x b = psiPoint red ⟨g,(invol_iff _).mpr hi⟩ := Subtype.ext htb
    rw [← expPoint_equivariant]
    change (expPoint red (tr x b)).val = g
    rw [hx',expPoint_psiPoint]
  have hc' : G.Closed (H : Set (G.Point K)) := neutral_closed (Hull.centralizer_closed _)
  refine ⟨B,C,hB,hC,hBC,d',⟨hR,hk,hy,hg,hi,hw,weyl_of_normalizer red d' hw hi,
    normalizer_reflections red d' hw,ht⟩,ng,no,x,hm,JL,dL,e,hx,?_,hp,hc,
    ⟨p,⟨Hull.point_inj H (hn.trans (Hull.incl_member H hm).symm),rfl⟩,?_⟩,
    b,⟨hb,(Hull.rational H hc').le hb'⟩,eq⟩
  · intro ho
    apply ng
    apply open_translate (D.plus.inv_mem hb) _ ho
    rw [← eq,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one]
  intro z hz
  apply hu z
  rw [hz.1,Hull.incl_member]

/-- With opposite Borels the signed class label is open but the raw display
cannot be the projection of any choice of the negative cascade sum. -/
theorem SignedAt.cell_without_matrix (q : SignedAt E r J d g w c k y)
    (red : G.Reductive) (hπ : CentralIsogeny π) (hl : 1 ≤ r) (hr : r ≤ n)
    (he : alt = true → Even r) (hb : Based alt d (weights c k))
    (d' : (oppositeFlag J).Data) :
    let D := oppositeFlag J
    let H := moving_group D g
    let j := Hull.incl H
    SignedAt E r D d' g w c k y ∧ OpenAt D g ∧
      (∃ x : Null G, project π x.val = printed K n r alt ∧
        OpenCell D (expPoint red x).val g ∧ ¬ OpenAt D (expPoint red x).val) ∧
      ∃ (JL : (Hull.scheme H).Flag) (dL : JL.Data) (e : JL.P ≃ₗ[ℤ] D.P),
        RootPosition d' j dL e w ∧ levi_cascade dL e ≠ rootsOfBlocks (weights c k) (indices n r) ∧
        ∀ p : dL.CascadeParameters, project π (j.tangent p.X) ≠ printed K n r alt := by
  obtain ⟨q',z⟩ := q.reverse_realized red hπ hl hr he hb d'
  obtain ⟨x,hx,-⟩ := z.cell.lifts false
  obtain ⟨_,hno,hcell⟩ := z.opposite x hx
  obtain ⟨redL,hι,_,JL,dL,e,hp,_⟩ := z.moving
  obtain ⟨_,_,test,labels,both⟩ := q'.same_flag red hπ hl hr he redL hι hp x hx
  have ne : levi_cascade dL e ≠ rootsOfBlocks (weights c k) (indices n r) := by
    intro eq
    obtain ⟨_,⟨_,_,_,ho,_⟩,_⟩ := both.mpr ⟨eq,labels.mp hcell⟩
    exact hno ho
  exact ⟨q',z.cell.atLift,⟨x,hx,hcell,hno⟩,JL,dL,e,hp,ne,fun p h => ne ((test p).mp h).2⟩

#print axioms SignedAt.matrix_without_cell
#print axioms SignedAt.cell_without_matrix
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
