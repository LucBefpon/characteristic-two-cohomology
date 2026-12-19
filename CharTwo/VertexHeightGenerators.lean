import CharTwo.VertexHeightBasis

/-!
# Lifting generators and independent families separately

Filtered lifting of a homogeneous spanning family needs no regularity.
For independence of the lifted family only the largest index occurring
in a proposed relation is needed.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular Free
set_option autoImplicit false

variable {I K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R}

namespace Associated.Rep

variable {A : Transfer.Associated K J HC HR} {m n : ℤ} {x : C} {y : R}

theorem lower (h : A.Rep m x y) (hm : m < n) : A.Rep n 0 y :=
  ⟨J.mono hm.le h.choose, ((J.term_zero_iff _).mpr (J.mono (by omega) h.choose)).trans
    (map_zero _).symm⟩

theorem sum {z : I → C} {u : I → R} {S : Finset I}
    (h : ∀ i ∈ S, A.Rep n (z i) (u i)) :
    A.Rep n (∑ i ∈ S, z i) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact A.zero _
  | insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Associated.Rep

namespace Height

variable (E : Height K J HC) {w : I → ℕ} {v : I → C} {u : I → R}

theorem independent (h : ∀ i, E.A.Rep (w i) (v i) (u i))
    (hv : LinearIndependent K v) : LinearIndependent K u := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro S c he k hk
  by_contra hn
  let T := S.filter fun i => c i ≠ 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T w ⟨k,Finset.mem_filter.mpr ⟨hk,hn⟩⟩
  let b (i : I) := if w i = w j then c i else 0
  have hr (i : I) (hi : i ∈ T) : E.A.Rep (w j) (b i • v i) (c i • u i) := by
    by_cases he : w i = w j
    · rw [show b i = c i from ite_eq_left he,← he]
      exact (h i).smul _
    rw [show b i = 0 from ite_eq_right he,zero_smul]
    exact ((h i).smul (c i)).lower (by exact_mod_cast lt_of_le_of_ne (hmax i hi) he)
  have hz : ∑ i ∈ T, c i • u i = 0 := by
    rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hi'
    have hc : c i = 0 := by_contra (fun hn => hi' (Finset.mem_filter.mpr ⟨hi,hn⟩))
    rw [hc,zero_smul]
  have he' := (Associated.Rep.sum hr).zero_of_lower
    (by rw [hz];exact Submodule.zero_mem _)
  have hc := hv T b he' j hj
  rw [show b j = c j from ite_eq_left rfl] at hc
  exact (Finset.mem_filter.mp hj).2 hc

theorem spans (G : Grading (algebraMap K C) HC)
    (h : ∀ i, E.A.Rep (w i) (v i) (u i)) (hg : ∀ i, HC (w i) (v i))
    (hv : Submodule.span K (Set.range v) = ⊤) : Submodule.span K (Set.range u) = ⊤ := by
  let S := Submodule.span K (Set.range u)
  have aux (n : ℕ) (x : C) : ∃ y ∈ S, E.A.Rep n (E.A.proj n x) y := by
    have hx : x ∈ Submodule.span K (Set.range v) := by rw [hv];trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [E.projection G,G.on_pure (hg i)]
      split
      · next he =>
          rw [he]
          exact ⟨u i,Submodule.subset_span (Set.mem_range_self _),h i⟩
      exact ⟨0,S.zero_mem,E.A.zero _⟩
    | zero => rw [map_zero];exact ⟨0,S.zero_mem,E.A.zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,hr⟩ := hx
      obtain ⟨b,hb,hs⟩ := hy
      rw [map_add]
      exact ⟨a+b,S.add_mem ha hb,hr.add hs⟩
    | smul c x _ hx =>
      obtain ⟨a,ha,hr⟩ := hx
      rw [map_smul]
      exact ⟨c • a,S.smul_mem c ha,hr.smul c⟩
  have step (n : ℕ) (y : R) (hy : y ∈ J.space ((n : ℤ)-1)) : y ∈ S := by
    induction n generalizing y with
    | zero =>
      have hz : y = 0 := E.A.zero_low (show ((0 : ℕ) : ℤ)-1 < 0 by decide) ⟨y,hy⟩
      rw [hz]
      exact S.zero_mem
    | succ n ih =>
      rw [Nat.cast_succ,add_sub_cancel_right] at hy
      let z := E.A.equiv.symm (J.term n ⟨y,hy⟩)
      have hr : E.A.Rep n z y := ⟨hy,(E.A.equiv.apply_symm_apply _).symm⟩
      obtain ⟨x,hx,hz⟩ := aux n z
      rw [hr.fixed] at hz
      obtain ⟨hl,he⟩ := hz
      have hm := ih (y-x) ((J.term_eq_iff ⟨_,hy⟩ ⟨_,hl⟩).mp (hr.choose_spec.trans he.symm))
      simpa only [sub_add_cancel] using S.add_mem hm hx
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨m,hm⟩ := J.exhaustive y
  exact step (m.toNat+1) y (J.mono (by omega) hm)

end Height
end CharTwo.Vertex.Transfer
