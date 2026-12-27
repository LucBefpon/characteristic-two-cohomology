import EveSpinRoots
import TFBridgeSigned
import PhaseTwo.RepOrder

/-! Choosing a chamber on the marked split torus, and checking the chamber
of the supplied vector model without changing its Borel. -/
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

def Based (alt : Bool) (d : J.Data) (u : Fin n → J.P) : Prop :=
  ∀ a, a ∈ d.roots ↔ Pos alt u a

theorem flip_pair (a b : CharTwo.Lattice m) : pair a b = pair b a := by
  simp only [Lattice.pair,mul_comm]

theorem Axes.line (h : Axes u) (c : Fin n → ℤ) :
    ∃ θ, ∀ i, pair (u i) θ = 2 * c i := by
  choose y hy using h
  refine ⟨∑ i, c i • y i,fun j => ?_⟩
  rw [flip_pair,sum_pair]
  have hh (i : Fin n) : pair (c i • y i) (u j) = c i * (if j = i then 2 else 0) := by
    rw [smul_pair,flip_pair,hy]
  simp only [hh,mul_ite,mul_zero]
  simp [mul_comm]

theorem Axes.descending (h : Axes u) :
    ∃ θ, ∀ a, Pos alt u a → 0 < pair a θ := by
  obtain ⟨θ,ht⟩ := h.line (fun i => (n : ℤ) - i.val)
  refine ⟨θ,fun a ha => ?_⟩
  rcases ha with ⟨-,i,rfl⟩|⟨i,j,hij,b,rfl⟩
  · rw [ht]
    omega
  cases b <;> simp only [pm,Bool.false_eq_true,ite_false,ite_true,add_pair,neg_pair,ht] <;> omega

def onTorus (T : G.Torus m) (hT : T.Maximal) {B C : Subgroup (G.Point K)}
    (hb : G.Borel B) (hc : G.Borel C) (e : B ⊓ C = T.τ.range) : G.Flag :=
  ⟨m,T,hT,B,C,hb,hc,e⟩

def chart (k i : Fin n) : CharTwo.Lattice n :=
  if i = k then -(unitVector k + 1) else unitVector i

omit [CharP K 2] in
theorem chart_char (k i : Fin n) (t : TorusPoints K n) :
    character (chart k i) t = Direct.multiplier k t i := by
  have hh : character (1 : CharTwo.Lattice n) t = ∏ j, t j := by simp [character]
  unfold chart Direct.multiplier
  split
  · rw [character_neg,character_add,character_unit,hh]
  rw [character_unit]

theorem chart_pair (k i : Fin n) (y : CharTwo.Lattice n) :
    pair (chart k i) y = Direct.exponents k y i := by
  have hh (j) : pair (unitVector j) y = y j := by rw [flip_pair,pair_unit]
  have ho : pair (1 : CharTwo.Lattice n) y = ∑ j, y j := by simp [Lattice.pair]
  unfold chart Direct.exponents
  split
  · rw [neg_pair,add_pair,hh,ho]
  rw [hh]

theorem chart_axes (k : Fin n) : Axes (chart k) := by
  intro i
  obtain ⟨y,hy⟩ := (Direct.even_sum_iff k (fun j => if j = i then 2 else 0)).mpr
    (by simp)
  exact ⟨y,fun j => (chart_pair k j y).trans (congrFun hy j)⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Slots.based {u : Fin n → J.P} (h : Slots π J.T o u)
    (red : G.Reductive) (hp : CentralIsogeny π) (hn : 0 < n) (hd : alt = true → 2 ≤ n)
    (h₂ : Axes u) {θ : J.Y}
    (hb : ∀ a ∈ d.roots, 0 < pair a θ) (hθ : ∀ a, Pos alt u a → 0 < pair a θ) :
    Based alt d u := by
  intro a
  constructor
  · intro ha
    have hs := (h.signed red hp hn hd h₂ d a).mp ((d.mem_signedRoots _).mpr (.inl ha))
    refine hs.resolve_right fun he => ?_
    have h₁ := hb a ha
    have h₂' := hθ _ he
    rw [neg_pair] at h₂'
    omega
  intro ha
  have hs := (d.mem_signedRoots _).mp ((h.signed red hp hn hd h₂ d a).mpr (.inl ha))
  refine hs.resolve_right fun he => ?_
  have h₁ := hθ _ ha
  have h₂' := hb _ he
  rw [neg_pair] at h₂'
  omega

theorem Slots.chamber (h : Slots π T o u) (red : G.Reductive) (hp : CentralIsogeny π)
    (hn : 0 < n) (hd : alt = true → 2 ≤ n) (hT : T.Maximal) (h₂ : Axes u) :
    ∃ (B C : Subgroup (G.Point K)) (hb : G.Borel B) (hc : G.Borel C) (e : B ⊓ C = T.τ.range),
      ∀ d : (onTorus T hT hb hc e).Data, Based alt d u := by
  obtain ⟨θ,hθ⟩ := h₂.descending (alt := alt)
  have hr : T.RegularLine θ := by
    intro a ha x hx hw
    rcases h.shape red hp ha hx hw with hp|hm
    · exact (hθ _ hp).ne'
    have he := hθ _ hm
    rw [neg_pair] at he
    omega
  obtain ⟨B,C,hb,hc,e,he⟩ := inherited_chamber red T hT hr
  refine ⟨B,C,hb,hc,e,fun d => Slots.based (J := onTorus T hT hb hc e)
    h red hp hn hd h₂ (θ := θ) ?_ hθ⟩
  intro a ha
  obtain ⟨ha,v,hv,hne,hw⟩ := (d.positive _).mp ha
  exact he a ha v hv hne hw

open Orthogonal
variable (M : Orthogonal.Vector d n alt)

theorem vector_slots : Slots (projection M.red M.family) J.T true M.c.u := by
  intro t i b
  rw [vector_ground]
  cases b <;> rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem vector_axes : Axes M.c.u := by
  intro i
  obtain ⟨y,h,_⟩ := twice_coordinate M.c i
  exact ⟨y,h⟩

theorem vector_heights (i : Fin n) :
    d.height (M.c.u i) = 2 * ((n : ℤ) - i.val - (if alt then 1 else 0)) := by
  have step (i j : Fin n) (h : i.val + 1 = j.val) :
      d.height (M.c.u i) - d.height (M.c.u j) = 2 := by
    rw [Flag.Data.height,Flag.Data.height,← sub_pair,← M.c.root i j h]
    exact d.simple_height M.red (M.c.s i).property
  refine down_all (P := fun i => d.height (M.c.u i) =
    2 * ((n : ℤ) - i.val - (if alt then 1 else 0))) M.c.size ?_ ?_ i
  · have h := d.simple_height M.red (M.c.s (last M.c.size)).property
    have hl : (last M.c.size).val + 1 = n := by
      have := M.c.size
      simp only [last]
      omega
    cases alt
    · rw [(M.c.B rfl).endRoot] at h
      simp only [Bool.false_eq_true,ite_false]
      omega
    rw [(M.c.D rfl).endRoot,d.height_add] at h
    have hs := step _ _ (prev_last M.c.size)
    simp only [ite_true]
    omega
  intro i j hij ih
  have hs := step i j hij
  omega

theorem vector_based : Based alt d M.c.u := by
  apply (vector_slots M).based M.red (vector_cover M).isogeny
    (by have := M.c.size; omega) (fun _ => by have := M.c.size; omega) (vector_axes M)
    (θ := d.twiceRho) (d.index_geometry M.red).1.positive
  intro a ha
  change 0 < d.height a
  rcases ha with ⟨h,i,rfl⟩|⟨i,j,hij,b,rfl⟩
  · rw [vector_heights,h,ite_eq_right (by decide : false ≠ true)]
    omega
  have neg (v : J.P) : d.height (-v) = -d.height v := neg_pair _ _
  rw [d.height_add]
  cases b
  · change 0 < d.height (M.c.u i) + d.height (M.c.u j)
    rw [vector_heights,vector_heights]
    split <;> omega
  change 0 < d.height (M.c.u i) + d.height (-M.c.u j)
  rw [neg,vector_heights,vector_heights]
  omega

#print axioms chart_axes
#print axioms Slots.chamber
#print axioms vector_slots
#print axioms vector_heights
#print axioms vector_based
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
