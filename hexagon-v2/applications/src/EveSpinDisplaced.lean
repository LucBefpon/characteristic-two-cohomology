import EveSpinExact

/-! Move the fixed axes ahead of the moving ones. The signed cascade and
its coefficient-one representative survive, while the open label fails. -/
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

omit [CharP K 2] in
theorem Axes.displaced (h : Axes u) (hs : Prefix u r w) (hl : 1 ≤ r) (hr : r < n) :
    ∃ θ, (∀ a, Pos alt u a → pair a θ ≠ 0) ∧
      (∀ a, Pos alt u a → w a = -a → 0 < pair a θ) ∧
      ∃ i j, i < j ∧ i.val < r ∧ r ≤ j.val ∧
        0 < pair (u j - u i) θ ∧ 0 < pair (u i + u j) θ := by
  obtain ⟨θ,ht⟩ := h.line (fun i => if i.val < r then (r : ℤ) - i.val else (n : ℤ) + r - i.val)
  have pos (i) : 0 < pair (u i) θ := by rw [ht]; split <;> omega
  refine ⟨θ,?_,?_,⟨0,by omega⟩,⟨r,hr⟩,hl,hl,le_rfl,?_,?_⟩
  · rintro a (⟨-,i,rfl⟩|⟨i,j,ij,b,rfl⟩)
    · exact (pos i).ne'
    rw [add_pair,pm_pair,ht,ht]
    split_ifs <;> omega
  · rintro a (⟨-,i,rfl⟩|⟨i,j,ij,b,rfl⟩) ha
    · exact pos i
    have hj := (hs.long_iff h ij b).mp ha
    rw [add_pair,pm_pair,ht,ht,ite_eq_left (show i.val < r by omega),ite_eq_left hj]
    split <;> omega
  · rw [sub_pair,ht,ht]
    simp only [lt_self_iff_false,ite_false,ite_true,show 0 < r from hl]
    omega
  rw [add_pair]
  exact add_pos (pos _) (pos _)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Slots.displaced (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r < n) (he : alt = true → Even r) (h₂ : Axes u)
    (hs : Prefix u r w) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∀ d' : D.Data,
        (∀ a, w a = -a → (a ∈ d'.roots ↔ Pos alt u a)) ∧
        ∃ a ∈ d'.roots, w a ≠ a ∧ w a ∈ d'.roots := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr.le he
  obtain ⟨θ,hreg,hm,i,j,ij,hi,hj,hsub,hadd⟩ := h₂.displaced (alt := alt) hs hl hr
  have reg : J.T.RegularLine θ := by
    intro a ha x hx hw
    rcases h.shape red hπ ha hx hw with hp|hn
    · exact hreg _ hp
    have q := hreg _ hn
    rwa [neg_pair,neg_ne_zero] at q
  obtain ⟨B,C,hB,hC,hBC,hpos⟩ := inherited_chamber red J.T J.maximal reg
  let D := onTorus J.T J.maximal hB hC hBC
  refine ⟨B,C,hB,hC,hBC,fun d' => ?_⟩
  have iff : ∀ a : J.P, a ∈ d'.signedRoots ↔ Pos alt u a ∨ Pos alt u (-a) :=
    Slots.signed (J := D) red hπ hn hd h h₂ d'
  have pos (a : J.P) (ha : a ∈ d'.roots) : 0 < pair a θ := by
    obtain ⟨hne,x,hx,hx',hw⟩ := (d'.positive _).mp ha
    exact hpos a hne x hx hx' hw
  have root (a) (ha : Pos alt u a ∨ Pos alt u (-a)) (hp : 0 < pair a θ) : a ∈ d'.roots := by
    refine ((d'.mem_signedRoots _).mp ((iff a).mpr ha)).resolve_right fun hneg => ?_
    have q := pos (-a) hneg
    rw [neg_pair] at q
    omega
  constructor
  · intro a ha
    refine ⟨fun hb => ?_,fun hb => root _ (.inl hb) (hm _ hb ha)⟩
    refine ((iff a).mp ((d'.mem_signedRoots _).mpr (.inl hb))).resolve_right fun hneg => ?_
    have q := hm (-a) hneg (by rw [map_neg,ha])
    have z := pos _ hb
    rw [neg_pair] at q
    omega
  have e : w (u j - u i) = u i + u j := by
    rw [map_sub,hs i,hs j,ite_eq_left hi,ite_eq_right (not_lt.mpr hj)]
    abel
  refine ⟨u j - u i,root _ (.inr (.inr ⟨i,j,ij,true,?_⟩)) hsub,?_,?_⟩
  · exact (neg_sub _ _).trans (sub_eq_add_neg _ _)
  · rw [e]
    intro eq
    have h' : u i + u j = -u i + u j := eq.trans (by abel)
    exact h₂.no_neg i (add_right_cancel h')
  rw [e]
  exact root _ (.inl (.inr ⟨i,j,ij,false,rfl⟩)) hadd

variable [Algebra.FiniteType K B₀]

omit [Algebra.FiniteType K A] in
theorem Slots.restricted (h : Slots π J.T o u) (h₂ : Axes u)
    (hm : ∀ a, w a = -a → (a ∈ d.roots ↔ Pos alt u a))
    (hs : Prefix u r w) (hr : r ≤ n) (he : alt = true → Even r)
    (redL : L.Reductive) (hp : RootPosition d ι dL e w) :
    _root_.PhaseTwo.Rep.levi_cascade dL e = rootsOfBlocks u (indices n r) := by
  have roots (a : JL.P) : a ∈ dL.roots ↔ OnList alt (alongLevi e u) (indices n r) a := by
    have eq : e a ∈ d.roots ∧ w (e a) = -(e a) ↔ Pos alt u (e a) ∧ w (e a) = -(e a) :=
      ⟨fun t => ⟨(hm _ t.2).mp t.1,t.2⟩,fun t => ⟨(hm _ t.2).mpr t.1,t.2⟩⟩
    rw [hp.positive,eq,← OnList.prefix_iff h₂ hs]
    have hi (i : Fin n) : e a = u i ↔ a = alongLevi e u i := by
      rw [alongLevi,LinearEquiv.eq_symm_apply]
    have hj (i j : Fin n) (b : Bool) :
        e a = u i + pm b (u j) ↔ a = alongLevi e u i + pm b (alongLevi e u j) := by
      rw [alongLevi,alongLevi,← map_pm e.symm,← map_add,LinearEquiv.eq_symm_apply]
    simp only [OnList,hi,hj]
  have s := (dL.index_geometry redL).1
  have hc : dL.cascade = rootsOfBlocks (alongLevi e u) (indices n r) :=
    s.component_cascade.unique ((s.subsystem.cascade_iff s.positive).mp
      (cascade_list (indices_lt _ _) (by rw [indices_length hr]; exact he)
        roots (fun ij b ha => h.moving_coroot h₂ hp ij b ha) (fun a ha => (dL.reflection a ha).1)))
  rw [_root_.PhaseTwo.Rep.levi_cascade,hc,map_rootsOfBlocks]

#print axioms Slots.displaced
#print axioms Slots.restricted
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
