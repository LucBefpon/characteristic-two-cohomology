import PhaseTwo.ManuscriptEarlyKoszulLeading

/-! # Filling the leading part of a relation -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

namespace Filtered
variable {Dg : Filtered R B H} {m n p : ℤ} {a b : D I} {X Y Z : Slots I}
  {x y : X.idx → B} {f : Arrow R X Y} {g : X.idx → Y.idx → B}

variable [Fintype I] {r : ℕ} {U : Slots I}
  {k : Arrow R U X} {l : U.idx → X.idx → B}

/-- A leading cycle in nonzero internal degree has positive
multidegree if it is nonzero. -/
theorem lift_piece (hf : Stage R r f) (hk : Leads r k f)
    (hg : Dg.Lifts f g) (hl : Dg.Lifts k l)
    (hx : x ∈ Dg.window X p m) (hp : p ≠ 0) (hz : action g B x = 0) (a : D I) :
    ∃ y ∈ Dg.window U p m, ∀ b,
      Dg.row X m (action l B y) b = if b = a then Dg.row X m x b else 0 := by
  by_cases hn : Dg.row X m x a = 0
  · refine ⟨0,Submodule.zero_mem _,fun b => ?_⟩
    rw [map_zero,row_zero]
    split
    · next h => rw [h,hn]
    · rfl
  have ha := row_grade hx hn
  have hh := hg.cycle hx.2 hz a
  have h₀ := rows_pos (cycles_iff.mp hh).1 hn
  have ha' : 0 < size a := lt_of_le_of_ne (size_nonneg h₀) (by
    intro h
    apply hp
    rw [← ha.2,size_eq h₀ h.symm,map_zero])
  obtain ⟨y,hy,he⟩ := hk.active hf ha' hh
  obtain ⟨v,hv⟩ := Dg.represents_exists hy
  have hv' : v ∈ Dg.window U p m := by rw [← ha.1,← ha.2];exact hv.1
  refine ⟨v,hv',?_⟩
  intro b
  rw [hl.leading hv'.2,← ha.1]
  by_cases hb : b = a
  · subst b
    rw [ite_eq_left rfl,hv.row_eq,he,ha.1]
  · rw [ite_eq_right hb,hv.other hb,map_zero]

theorem lift_layer (hf : Stage R r f) (hk : Leads r k f)
    (hg : Dg.Lifts f g) (hl : Dg.Lifts k l)
    (hx : x ∈ Dg.window X p m) (hp : p ≠ 0) (hz : action g B x = 0) :
    ∃ y ∈ Dg.window U p m, x - action l B y ∈ Dg.window X p (m-1) := by
  choose v hv he using lift_piece hf hk hg hl hx hp hz
  let s := Dg.points X m x
  let y := ∑ a ∈ s, v a
  have hy : y ∈ Dg.window U p m := Submodule.sum_mem _ (fun i _ => hv i)
  have hi := hl.acts hy
  have hm := Submodule.sub_mem _ hx hi
  refine ⟨y,hy,hm.1,(row_lower hm.2).mp ?_⟩
  intro b
  rw [row_sub hx.2 hi.2,sub_eq_zero]
  unfold y
  rw [map_sum,row_sum _ _ (fun i _ => (hl.acts (hv i)).2)]
  simp only [he,Finset.sum_ite_eq]
  by_cases hb : b ∈ s
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb]
    exact Classical.byContradiction (fun hn => hb (row_points hn))

end Filtered

end
end PhaseTwo.Manuscript.Koszul
