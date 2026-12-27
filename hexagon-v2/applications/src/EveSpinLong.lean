import EveSpinReflect

/-! On a normalized long root, the representative exchanges two pairs of
lines with coefficient one, fixing all unused slots. -/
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
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] {a : J.P} {u : Fin n → J.P} {i j : Index n alt}

def pos (alt : Bool) (k : Fin n) (b : Bool) : Index n alt := .inl (Sp.place (k,b))

omit [CharP K 2] [IsAlgClosed K] in
theorem level_pos (y : J.Y) (k : Fin n) (b : Bool) :
    level o u y (pos alt k b) = if b = o then pair (u k) y else -pair (u k) y := by
  rw [level,pos,row_slot]
  split <;> simp only [neg_pair]

omit [CharP K 2] [IsAlgClosed K] in
theorem level_bound {y : J.Y} {m : ℤ} (hm : 0 ≤ m)
    (hy : ∀ k, -m ≤ pair (u k) y ∧ pair (u k) y ≤ m) (j : Index n alt) :
    -m ≤ level o u y j ∧ level o u y j ≤ m := by
  rcases j with j|t
  · obtain ⟨⟨k,b⟩,rfl⟩ := (Sp.place_bijective n).2 j
    change -m ≤ level o u y (pos alt k b) ∧ level o u y (pos alt k b) ≤ m
    rw [level_pos]
    have := hy k
    split <;> omega
  simp only [level,row,zero_pair]
  omega

omit [CharP K 2] [IsAlgClosed K] in
theorem slot_entry (M : End n alt K) (k : Fin n) (b : Bool) (i : Index n alt) :
    M.mulVec (slot K alt k b) i = M i (pos alt k b) := by
  rw [slot_letter,Matrix.mulVec_single_one]
  rfl

theorem Slots.middle_slot (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hl : ∀ k : Index n alt, -2 ≤ level o u (d.coroot a) k) {k : Fin n} {b : Bool}
    (hj : level o u (d.coroot a) (pos alt k b) = 0)
    (hz : (project π p.minus.vector).mulVec (slot K alt k b) = 0) :
    (R π p.n).mulVec (slot K alt k b) = slot K alt k b := by
  have he (l : Index n alt) : project π p.minus.vector l (pos alt k b) = 0 := by
    rw [← slot_entry (project π p.minus.vector) k b l,hz,Pi.zero_apply]
  apply funext
  intro i
  rw [slot_entry,h.middle p ha hl hj he,← slot_entry (1 : End n alt K) k b i,Matrix.one_mulVec]

theorem Slots.long_switch (h : Slots π J.T o u) (h₂ : Axes u)
    {i j : Fin n} (ij : i < j) (b : Bool) (p : d.Root (u i + pm b (u j)))
    (ha : u i + pm b (u j) ∈ d.roots)
    (hv : Blade u o (u i + pm b (u j)) (project π p.minus.vector))
    (k : Fin n) (c : Bool) :
    (R π p.n).mulVec (slot K alt k c) =
      if k = i then slot K alt j (if b then c else !c)
      else if k = j then slot K alt i (if b then c else !c)
      else slot K alt k c := by
  let t := if b then o else !o
  have ew : project π p.minus.vector = wedge (slot K alt i (!o)) (slot K alt j t) :=
    Blade.unique h₂ hv (.inr ⟨i,j,ij,b,rfl,rfl⟩)
  let y := d.coroot (u i + pm b (u j))
  have hl (l : Index n alt) : -1 ≤ level o u y l ∧ level o u y l ≤ 1 := by
    apply level_bound (by decide) _ l
    intro s
    rw [show pair (u s) y = _ from h.coroot h₂ ij b ha s]
    split_ifs <;> omega
  have top (s : Fin n) (e : Bool) (hs : level o u y (pos alt s e) = 1) :
      (R π p.n).mulVec (slot K alt s e) =
        (wedge (slot K alt i (!o)) (slot K alt j t)).mulVec (slot K alt s e) := by
    rw [← ew]
    funext l
    rw [slot_entry,slot_entry,h.top_one p ha hl hs]
  have ai : (R π p.n).mulVec (slot K alt i o) = slot K alt j t := by
    have hi : level o u y (pos alt i o) = 1 := by
      rw [level_pos,ite_eq_left rfl,show pair (u i) y = _ from h.coroot h₂ ij b ha i,
        ite_eq_left rfl]
    rw [top i o hi,wedge_apply,B_diff ij.ne,B_same,zero_smul,one_smul,zero_add]
  have aj : (R π p.n).mulVec (slot K alt j (!t)) = slot K alt i (!o) := by
    have hj : level o u y (pos alt j (!t)) = 1 := by
      rw [level_pos,show pair (u j) y = _ from h.coroot h₂ ij b ha j,
        ite_eq_right ij.ne',ite_eq_left rfl]
      cases b <;> cases o <;> decide
    rw [top j (!t) hj,wedge_apply,B_diff ij.ne',B_comm,B_same,
      one_smul,zero_smul,add_zero]
  have bi := representative_back π p ai
  have bj := representative_back π p aj
  by_cases hi : k = i
  · subst k
    rw [ite_eq_left rfl]
    cases c <;> cases b <;> cases o <;> first | exact ai | exact bj
  rw [ite_eq_right hi]
  by_cases hj : k = j
  · subst k
    rw [ite_eq_left rfl]
    cases c <;> cases b <;> cases o <;> first | exact aj | exact bi
  rw [ite_eq_right hj]
  apply h.middle_slot p ha (fun l => le_trans (by decide) (hl l).1)
  · rw [level_pos,h.coroot h₂ ij b ha,ite_eq_right hi,ite_eq_right hj,neg_zero,ite_self]
  rw [ew,wedge_apply,B_diff hj,B_diff hi,zero_smul,zero_smul,add_zero]

theorem Slots.pair_switch (h : Slots π J.T o u) (h₂ : Axes u)
    {i j : Fin n} (ij : i < j)
    (p : d.Root (u i + u j)) (q : d.Root (u i - u j))
    (ha : u i + u j ∈ d.roots) (hb : u i - u j ∈ d.roots)
    (hp : Blade u o (u i + u j) (project π p.minus.vector))
    (hq : Blade u o (u i - u j) (project π q.minus.vector))
    (k : Fin n) (c : Bool) :
    (R π (p.n*q.n)).mulVec (slot K alt k c) =
      slot K alt k (if k = i ∨ k = j then !c else c) := by
  have h1 := h.long_switch h₂ ij false p ha hp
  have h2 := h.long_switch h₂ ij true q hb hq
  rw [R_mul,← Matrix.mulVec_mulVec,h2]
  by_cases hi : k = i
  · subst k
    simp only [ite_true,h1,ite_eq_right ij.ne',true_or,
      Bool.false_eq_true,ite_false]
  rw [ite_eq_right hi]
  by_cases hj : k = j
  · subst k
    simp only [ite_true,h1,or_true,Bool.false_eq_true,ite_false]
  rw [ite_eq_right hj,h1,ite_eq_right hi,ite_eq_right hj,ite_eq_right (not_or.mpr ⟨hi,hj⟩)]

#print axioms Slots.middle_slot
#print axioms Slots.long_switch
#print axioms Slots.pair_switch
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
