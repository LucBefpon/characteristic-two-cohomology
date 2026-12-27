import EveSpinLong

/-! The short-root column has a quadratic term. The radical has norm one,
so norm preservation forces its opposite-slot coefficient to be one. -/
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

theorem Slots.short_coroot (h : Slots π J.T o u) (h₂ : Axes u)
    {i : Fin n} (ha : u i ∈ d.roots) (k : Fin n) :
    pair (u k) (d.coroot (u i)) = if k = i then 2 else 0 := by
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl]
    exact (d.reflection _ ha).1
  rw [ite_eq_right hk]
  obtain ⟨g,hg⟩ := d.reflection_normalizes _ ha
  obtain ⟨l,b,he⟩ := h.permutes h₂ (g := g) (w := reflEquiv d _ ha) hg k
  change u k - pair (u k) (d.coroot (u i)) • u i = pm b (u l) at he
  obtain ⟨Y,hY⟩ := h₂ k
  have h1 := congrArg (fun x => pair x Y) he
  simp only [sub_pair,smul_pair,pm_pair,hY,ite_eq_right (Ne.symm hk),ite_true,mul_zero,sub_zero] at h1
  have hl : l = k := by
    by_contra hn
    rw [ite_eq_right hn] at h1
    split at h1 <;> omega
  subst l
  obtain ⟨Z,hZ⟩ := h₂ i
  have h2 := congrArg (fun x => pair x Z) he
  simp only [sub_pair,smul_pair,pm_pair,hZ,ite_eq_right hk,ite_true,neg_zero,ite_self] at h2
  omega

omit [IsAlgClosed K] in
theorem short_norm {i : Fin n} (hf : alt = false) (z : K)
    (hh : form (slot K alt i o + rad K n alt + z • slot K alt i (!o)) =
      form (slot K alt i o)) : z = 1 := by
  have hr : form (rad K n alt) = 1 := by subst alt; exact q_Z _
  have hp : B (slot K alt i o + rad K n alt) (z • slot K alt i (!o)) = z := by
    rw [B_add,B_rad,B_comm,B_smul,B_comm,B_same,mul_one,add_zero]
  rw [q_add,q_add,hp,q_slot,hr,SO.form_smul,q_slot,B_comm,B_rad,mul_zero,
    zero_add,add_zero,add_zero] at hh
  exact add_left_cancel (hh.trans (Clifford.twice K (1 : K)).symm)

theorem Slots.short_top (h : Slots π J.T o u) (h₂ : Axes u)
    (hf : alt = false) {i : Fin n} (p : d.Root (u i)) (ha : u i ∈ d.roots)
    (hw : project π p.minus.vector = wedge (slot K alt i (!o)) (rad K n alt)) :
    (R π p.n).mulVec (slot K alt i o) = slot K alt i (!o) := by
  let y := d.coroot (u i)
  have hl (k : Index n alt) : -2 ≤ level o u y k ∧ level o u y k ≤ 2 := by
    apply level_bound (by decide) _ k
    intro s
    rw [show pair (u s) y = _ from h.short_coroot h₂ ha s]
    split <;> omega
  have ht : level o u y (pos alt i o) = 2 := by
    rw [level_pos,ite_eq_left rfl]
    exact (d.reflection _ ha).1
  have low (k : Index n alt) (hk : level o u y k = -2) : k = pos alt i (!o) := by
    rcases k with k|k
    · obtain ⟨⟨l,b⟩,rfl⟩ := (Sp.place_bijective n).2 k
      change level o u y (pos alt l b) = -2 at hk
      rw [level_pos,show pair (u l) y = _ from h.short_coroot h₂ ha l] at hk
      by_cases he : l = i
      · subst l
        cases o <;> cases b <;> first | rfl | simp at hk
      rw [ite_eq_right he,neg_zero,ite_self] at hk
      omega
    simp [level,row] at hk
  let z := R π p.n (pos alt i (!o)) (pos alt i o)
  have hn : (R π p.n).mulVec (slot K alt i o) = z • slot K alt i (!o) := by
    funext k
    rw [slot_entry,Pi.smul_apply,smul_eq_mul,slot_letter]
    by_cases he : k = pos alt i (!o)
    · subst k
      rw [pos,Pi.single_eq_same,mul_one]
      rfl
    unfold pos at he
    rw [Pi.single_eq_of_ne he,mul_zero]
    by_contra hk
    exact he (low k (by rw [h.reflection_level p ha hk,ht]))
  have hm : (R π (p.minus.u 1)).mulVec (slot K alt i o) =
      slot K alt i o + (project π p.minus.vector).mulVec (slot K alt i o) +
        (R π p.n).mulVec (slot K alt i o) := by
    funext k
    rw [Pi.add_apply,Pi.add_apply,slot_entry,slot_entry,slot_entry,h.top_two p ha hl ht,
      ← slot_entry (1 : End n alt K) i o k,Matrix.one_mulVec]
  rw [hw,wedge_apply,B_comm _ (rad K n alt),B_rad,B_same,zero_smul,one_smul,zero_add,hn] at hm
  have he : form ((R π (p.minus.u 1)).mulVec (slot K alt i o)) = form (slot K alt i o) :=
    (spec _ π).1.1.norm _
  rw [hm] at he
  rw [hn,short_norm hf z he,one_smul]

theorem Slots.short_switch (h : Slots π J.T o u) (h₂ : Axes u)
    (hf : alt = false) {i : Fin n} (p : d.Root (u i)) (ha : u i ∈ d.roots)
    (hv : Blade u o (u i) (project π p.minus.vector))
    (k : Fin n) (c : Bool) :
    (R π p.n).mulVec (slot K alt k c) =
      slot K alt k (if k = i then !c else c) := by
  have hw : project π p.minus.vector = wedge (slot K alt i (!o)) (rad K n alt) :=
    Blade.unique h₂ hv (.inl ⟨hf,i,rfl,rfl⟩)
  by_cases hi : k = i
  · subst k
    rw [ite_eq_left rfl]
    have ea := h.short_top h₂ hf p ha hw
    have eb := representative_back π p ea
    cases c <;> cases o <;> first | exact ea | exact eb
  rw [ite_eq_right hi]
  apply h.middle_slot p ha
  · intro l
    have hl (s : Fin n) : -2 ≤ pair (u s) (d.coroot (u i)) ∧
        pair (u s) (d.coroot (u i)) ≤ 2 := by
      rw [h.short_coroot h₂ ha s]
      split <;> omega
    exact (level_bound (o := o) (by decide) hl l).1
  · rw [level_pos,h.short_coroot h₂ ha,ite_eq_right hi,neg_zero,ite_self]
  rw [hw,wedge_apply,B_comm _ (rad K n alt),B_rad,B_diff hi,zero_smul,zero_smul,add_zero]

#print axioms Slots.short_coroot
#print axioms short_norm
#print axioms Slots.short_top
#print axioms Slots.short_switch
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
