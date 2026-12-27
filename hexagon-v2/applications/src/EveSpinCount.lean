import EveSpinChoice

/-! Count the positive roots and the fixed positive roots. The two orders
of distinct indices encode the sum and difference. A diagonal index is
present only for the short roots of B. -/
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

def gridRoot (u : Fin n → CharTwo.Lattice m) (x : Fin n × Fin n) : CharTwo.Lattice m :=
  if x.1 < x.2 then u x.1 + u x.2 else if x.2 < x.1 then u x.2 - u x.1 else u x.1

private theorem grid_form (u : Fin n → CharTwo.Lattice m) (x : Fin n × Fin n) :
    (∃ i, x = (i,i) ∧ gridRoot u x = u i) ∨
      ∃ i j : Fin n, i < j ∧ ∃ b : Bool, x = (if b then (j,i) else (i,j)) ∧
        gridRoot u x = u i + pm b (u j) := by
  obtain ⟨i,j⟩ := x
  rcases lt_trichotomy i j with h|rfl|h
  · exact .inr ⟨i,j,h,false,rfl,by simp [gridRoot,h,pm]⟩
  · exact .inl ⟨i,rfl,by simp [gridRoot]⟩
  exact .inr ⟨j,i,h,true,rfl,by simp [gridRoot,h,not_lt.mpr h.le,sub_eq_add_neg,pm]⟩

theorem Axes.grid_inj (h : Axes u) : Function.Injective (gridRoot u) := by
  intro x y he
  rcases grid_form u x with ⟨i,hx,e⟩|⟨i,j,ij,b,hx,e⟩ <;>
    rcases grid_form u y with ⟨k,hy,f⟩|⟨k,l,kl,c,hy,f⟩ <;> rw [e,f] at he
  · obtain ⟨rfl,-⟩ := h.sign_inj (i := i) (j := k) (b := false) (c := false) he
    exact hx.trans hy.symm
  · exact (h.short_long i kl c he).elim
  · exact (h.short_long k ij b he.symm).elim
  obtain ⟨rfl,rfl,rfl⟩ := h.long_inj ij kl he
  exact hx.trans hy.symm

def grid (alt : Bool) (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  if alt then (s ×ˢ s) \ s.image (fun i => (i,i)) else s ×ˢ s

theorem mem_grid {s : Finset (Fin n)} (i j : Fin n) :
    (i,j) ∈ grid alt s ↔ i ∈ s ∧ j ∈ s ∧ (alt = true → i ≠ j) := by
  cases alt
  · simp [grid]
  simp only [grid,ite_true,Finset.mem_sdiff,Finset.mem_product,Finset.mem_image,
    Prod.mk.injEq,true_implies]
  constructor
  · rintro ⟨⟨hi,hj⟩,h⟩
    exact ⟨hi,hj,fun eq => h ⟨i,hi,rfl,eq⟩⟩
  rintro ⟨hi,hj,h⟩
  refine ⟨⟨hi,hj⟩,?_⟩
  rintro ⟨_,_,rfl,rfl⟩
  exact h rfl

theorem grid_card (alt : Bool) (s : Finset (Fin n)) :
    (grid alt s).card = s.card * s.card - (if alt then s.card else 0) := by
  cases alt
  · simp [grid]
  have sub : s.image (fun i => (i,i)) ⊆ s ×ˢ s := by
    intro x hx
    obtain ⟨_,h,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨h,h⟩
  rw [grid,ite_eq_left rfl,ite_eq_left rfl,Finset.card_sdiff_of_subset sub,
    Finset.card_product,Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1)]

theorem grid_iff (s : Finset (Fin n)) (a : CharTwo.Lattice m) :
    a ∈ (grid alt s).image (gridRoot u) ↔ OnList alt u s.toList a := by
  simp only [OnList,Finset.mem_toList]
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    rcases grid_form u x with ⟨i,rfl,e⟩|⟨i,j,ij,b,rfl,e⟩
    · obtain ⟨hi,_,he⟩ := (mem_grid i i).mp hx
      exact .inl ⟨by cases alt <;> first | rfl | exact (he rfl rfl).elim,i,hi,e⟩
    cases b
    · obtain ⟨hi,hj,_⟩ := (mem_grid i j).mp hx
      exact .inr ⟨i,hi,j,hj,ij,false,e⟩
    obtain ⟨hj,hi,_⟩ := (mem_grid j i).mp hx
    exact .inr ⟨i,hi,j,hj,ij,true,e⟩
  rintro (⟨hf,i,hi,rfl⟩|⟨i,hi,j,hj,ij,b,rfl⟩)
  · exact Finset.mem_image.mpr ⟨(i,i),(mem_grid i i).mpr ⟨hi,hi,by simp [hf]⟩,by simp [gridRoot]⟩
  cases b
  · exact Finset.mem_image.mpr ⟨(i,j),(mem_grid i j).mpr ⟨hi,hj,fun _ => ij.ne⟩,
      by simp [gridRoot,ij,pm]⟩
  exact Finset.mem_image.mpr ⟨(j,i),(mem_grid j i).mpr ⟨hj,hi,fun _ => ij.ne'⟩,
    by simp [gridRoot,ij,not_lt.mpr ij.le,sub_eq_add_neg,pm]⟩

variable {v : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice m}

theorem Prefix.fixed_short (hs : Prefix u r v) (h : Axes u) (i : Fin n) :
    v (u i) = u i ↔ ¬i.val < r := by
  rw [hs i]
  split
  · exact iff_of_false (Ne.symm (h.no_neg i)) (not_not.mpr (by assumption))
  exact iff_of_true rfl (by assumption)

theorem Prefix.fixed_long (hs : Prefix u r v) (h : Axes u)
    {i j : Fin n} (ij : i < j) (b : Bool) :
    v (u i + pm b (u j)) = u i + pm b (u j) ↔ ¬i.val < r := by
  rw [map_add,map_pm,hs i,hs j]
  by_cases hi : i.val < r
  · rw [ite_eq_left hi]
    obtain ⟨y,hy⟩ := h i
    refine iff_of_false (fun he => ?_) (not_not.mpr hi)
    have hh := congrArg (fun a => pair a y) he
    split_ifs at hh <;> simp [add_pair,neg_pair,pm_pair,hy,ij.ne'] at hh
  rw [ite_eq_right hi,ite_eq_right (show ¬ j.val < r by omega)]
  exact iff_of_true rfl hi

theorem Prefix.fixed_iff (hs : Prefix u r v) (h : Axes u) (a : CharTwo.Lattice m) :
    Pos alt u a ∧ v a = a ↔ OnList alt u (Finset.univ \ initial n r).toList a := by
  have mem (i : Fin n) : i ∈ (Finset.univ \ initial n r).toList ↔ ¬i.val < r := by
    simp [initial]
  simp only [OnList,mem]
  constructor
  · rintro ⟨ha,he⟩
    rcases ha with ⟨hf,i,rfl⟩|⟨i,j,ij,b,rfl⟩
    · exact .inl ⟨hf,i,(hs.fixed_short h i).mp he,rfl⟩
    have hi := (hs.fixed_long h ij b).mp he
    exact .inr ⟨i,hi,j,by omega,ij,b,rfl⟩
  rintro (⟨hf,i,hi,rfl⟩|⟨i,hi,j,_,ij,b,rfl⟩)
  · exact ⟨.inl ⟨hf,i,rfl⟩,(hs.fixed_short h i).mpr hi⟩
  exact ⟨.inr ⟨i,j,ij,b,rfl⟩,(hs.fixed_long h ij b).mpr hi⟩

#print axioms Axes.grid_inj
#print axioms grid_card
#print axioms grid_iff
#print axioms Prefix.fixed_iff
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
