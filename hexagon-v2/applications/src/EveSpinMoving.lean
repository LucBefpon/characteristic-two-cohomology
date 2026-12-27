import EveSpinOpen
import PhaseTwo.ManuscriptOrbitMatch

/-! Positive roots and coroot evaluations in the actual moving Levi. -/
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
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}

def OnList (alt : Bool) (u : Fin n → CharTwo.Lattice m) (l : List (Fin n))
    (a : CharTwo.Lattice m) : Prop :=
  (alt = false ∧ ∃ i ∈ l, a = u i) ∨
  ∃ i ∈ l, ∃ j ∈ l, i < j ∧ ∃ b, a = u i + pm b (u j)

theorem OnList.prefix_iff {a : CharTwo.Lattice m} (h : Axes u)
    {v : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice m} (hs : Prefix u r v) :
    OnList alt u (indices n r) a ↔ Pos alt u a ∧ v a = -a := by
  constructor
  · rintro (⟨hf,i,hi,rfl⟩|⟨i,_,j,hj,hij,b,rfl⟩)
    · exact ⟨.inl ⟨hf,i,rfl⟩,(hs.short_iff h i).mpr ((indices_mem i).mp hi)⟩
    exact ⟨.inr ⟨i,j,hij,b,rfl⟩,(hs.long_iff h hij b).mpr ((indices_mem j).mp hj)⟩
  rintro ⟨ha,he⟩
  rcases ha with ⟨hf,i,rfl⟩|⟨i,j,hij,b,rfl⟩
  · exact .inl ⟨hf,i,(indices_mem i).mpr ((hs.short_iff h i).mp he),rfl⟩
  have hj := (hs.long_iff h hij b).mp he
  exact .inr ⟨i,(indices_mem i).mpr (by omega),j,(indices_mem j).mpr hj,hij,b,rfl⟩

def alongLevi {p : ℕ} (e : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice p)
    (u : Fin n → CharTwo.Lattice p) (i : Fin n) := e.symm (u i)

omit [CharP K 2] in
theorem Axes.pull {u : Fin n → J.P} (h : Axes u) (e : JL.P ≃ₗ[ℤ] J.P) :
    Axes (alongLevi e u) := by
  intro i
  obtain ⟨y,hy⟩ := h i
  refine ⟨dualMap e.toLinearMap y,fun j => ?_⟩
  rw [dual_pair,LinearEquiv.coe_coe,alongLevi,e.apply_symm_apply,hy]

omit [CharP K 2] in
theorem moving_roots {u : Fin n → J.P} (h : Axes u) (hb : Based alt d u)
    (hs : Prefix u r w) (hp : RootPosition d ι dL e w) (a : JL.P) :
    a ∈ dL.roots ↔ OnList alt (alongLevi e u) (indices n r) a := by
  rw [hp.positive,hb,← OnList.prefix_iff h hs]
  have hi (i : Fin n) : e a = u i ↔ a = alongLevi e u i := by
    rw [alongLevi,LinearEquiv.eq_symm_apply]
  have hj (i j : Fin n) (b : Bool) :
      e a = u i + pm b (u j) ↔ a = alongLevi e u i + pm b (alongLevi e u j) := by
    rw [alongLevi,alongLevi,← map_pm e.symm,← map_add,LinearEquiv.eq_symm_apply]
  simp only [OnList,hi,hj]

variable [IsAlgClosed K] {u : Fin n → J.P}

/- A normalizing reflection must permute the actual slots. Testing its formula
on the doubled axes forces both signs and all the off-support zeroes. -/
omit [CharP K 2] [IsAlgClosed K] in
theorem coroot_formula (h₂ : Axes u) {i j : Fin n} (hij : i < j) (b : Bool)
    (Y : J.Y) (hy : pair (u i + pm b (u j)) Y = 2)
    (hm : ∀ k, ∃ l c, u k - pair (u k) Y • (u i + pm b (u j)) = pm c (u l))
    (k : Fin n) :
    pair (u k) Y = if k = i then 1 else if k = j then (if b then -1 else 1) else 0 := by
  obtain ⟨yi,hi⟩ := h₂ i
  obtain ⟨yj,hj⟩ := h₂ j
  have eqs (s : Fin n) : ∃ (l : Fin n) (c : Bool),
      ((if s = i then 2 else 0) - pair (u s) Y * 2 =
        (if c then -(if l = i then 2 else 0) else (if l = i then 2 else 0))) ∧
      ((if s = j then 2 else 0) - pair (u s) Y * (if b then -2 else 2) =
        (if c then -(if l = j then 2 else 0) else (if l = j then 2 else 0))) := by
    obtain ⟨l,c,h⟩ := hm s
    have ei := congrArg (fun x => pair x yi) h
    have ej := congrArg (fun x => pair x yj) h
    simp only [sub_pair,smul_pair,add_pair,pm_pair,hi,hj,
      ite_eq_right hij.ne,ite_eq_right hij.ne',neg_zero,ite_self,add_zero,zero_add] at ei ej
    exact ⟨l,c,ei,ej⟩
  rw [add_pair,pm_pair] at hy
  have h1 : pair (u i) Y ≤ 1 := by
    obtain ⟨l,c,-,ej⟩ := eqs i
    rw [ite_eq_right hij.ne] at ej
    split_ifs at ej <;> omega
  have h2 : pair (u j) Y ≤ 1 ∧ -1 ≤ pair (u j) Y := by
    obtain ⟨l,c,ei,-⟩ := eqs j
    rw [ite_eq_right hij.ne'] at ei
    split_ifs at ei <;> omega
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl]
    split at hy <;> omega
  rw [ite_eq_right hk]
  by_cases hk' : k = j
  · subst k
    rw [ite_eq_left rfl]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hy ⊢ <;> omega
  rw [ite_eq_right hk']
  obtain ⟨l,c,ei,ej⟩ := eqs k
  by_cases he : l = i
  · rw [ite_eq_right hk',ite_eq_right (show l ≠ j by omega)] at ej
    split_ifs at ej <;> omega
  rw [ite_eq_right hk,ite_eq_right he] at ei
  split at ei <;> omega

theorem Slots.coroot (h : Slots π J.T o u) (h₂ : Axes u)
    {i j : Fin n} (hij : i < j) (b : Bool) (ha : u i + pm b (u j) ∈ d.roots)
    (k : Fin n) :
    pair (u k) (d.coroot (u i + pm b (u j))) =
      if k = i then 1 else if k = j then (if b then -1 else 1) else 0 := by
  apply coroot_formula h₂ hij b _ (d.reflection _ ha).1 _ k
  obtain ⟨g,hg⟩ := d.reflection_normalizes _ ha
  exact h.permutes h₂ (g := g) (w := reflEquiv d _ ha) hg

theorem Slots.moving_coroot (h : Slots π J.T o u) (h₂ : Axes u)
    (hp : RootPosition d ι dL e w) {i j : Fin n} (hij : i < j) (b : Bool)
    (ha : alongLevi e u i + pm b (alongLevi e u j) ∈ dL.roots) (k : Fin n) :
    pair (alongLevi e u k) (dL.coroot (alongLevi e u i + pm b (alongLevi e u j))) =
      if k = i then 1 else if k = j then (if b then -1 else 1) else 0 := by
  have hv := ((hp.positive _).mp ha).1
  rw [← levi_pair hp ha]
  simp only [alongLevi,map_add,map_pm,e.apply_symm_apply] at hv ⊢
  exact h.coroot h₂ hij b hv k

#print axioms moving_roots
#print axioms Slots.coroot
#print axioms Slots.moving_coroot
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
