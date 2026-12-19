import CharTwo.VertexDualSupport

/-!
# Local cohomology below the number of parameters

The division operators imply regularity of the separate powers in
every order. This rules out a surviving class in the previous top
degree when another parameter is added.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {S : Finset σ} {m n : ℕ} {i : σ} {j : ℤ}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g) (G : Grading (algebraMap K R) (Degree U))

include P in
theorem power_regular (hi : i ∉ S) {x : R} (h : r i^m * x ∈ powerIdeal r S m) :
    x ∈ powerIdeal r S m := by
  have hs {z : R} (hz : z ∈ powerIdeal r S m) : ∀ a, P.strip i m (a*z) ∈ powerIdeal r S m := by
    change z ∈ Submodule.span R ((fun j => r j^m) '' (S : Set σ)) at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l,hl,rfl⟩ := hy
      have hn : i ≠ l := fun he => hi (he.symm ▸ hl)
      intro a
      rw [P.strip_other hn]
      exact Ideal.mul_mem_left _ _ (generator_mem (fun j => r j^m) hl)
    | zero => intro a; rw [mul_zero,map_zero];exact Ideal.zero_mem _
    | add _ _ _ _ hb hc =>
      intro a
      rw [mul_add,map_add]
      exact Ideal.add_mem _ (hb a) (hc a)
    | smul b y _ hy =>
      intro a
      rw [smul_eq_mul,← mul_assoc]
      exact hy _
  have ht := hs h 1
  rwa [one_mul,mul_comm,P.strip_power] at ht

/-- Vanishing below the number of parameters at every separate power. -/
def Below (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (n : ℕ) : Prop :=
  ∀ {m k : ℕ} {j : ℤ} {x : Term K R k}, k < n →
    x ∈ closed U r S m k j → x ∈ boundary U r S m k j

include P G in
theorem Model.zero_of_power (M : Model U r S d n) (hi : i ∉ S)
    {z : Term K R n} (hz : z ∈ closed U r S m n j) (ha : r i^m • z = 0) :
    z ∈ boundary U r S m n j := by
  obtain ⟨x,hx,hb⟩ := M.onto hz
  have hr := power_degree P G i m
  have h := (boundary U r S m n (amount d m+j)).add_mem (boundary_smul hr hb rfl)
    (M.multiply hx hr)
  rw [smul_sub,sub_add_sub_cancel,ha,zero_sub,Submodule.neg_mem_iff] at h
  have ht : r i^m*x ∈ U.space (amount d m+j+shift d m n) := by
    rw [add_assoc]
    exact U.mul hr hx
  have he := (M.kernel hx).mpr (power_regular P hi ((M.kernel ht).mp h))
  simpa only [sub_add_cancel] using (boundary U r S m n j).add_mem hb he

variable [CharP K 2]

include P G in
theorem below_insert [DecidableEq σ] (hi : i ∉ S) (M : Model U r S d n)
    (h : Below U r S n) : Below U r (insert i S) (n+1) := by
  intro m k j x hk hx
  obtain ⟨hs,ha⟩ := stage_insert.mp hx.1
  have hc := mem_closed.mpr ⟨hs,(mem_closed.mp hx).2⟩
  have hb : x ∈ boundary U r S m k j := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | rfl
    · exact h hl hc
    exact M.zero_of_power P G hi hc ha
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨y,hy,he⟩ := mem_boundary.mp hb
    rw [← he]
    apply lift_boundary P G hi hy
    apply h (show k < n by omega)
    exact mem_closed.mpr ⟨stage_smul (power_degree P G _ _) hy rfl,
      by rw [map_smul,he,ha]⟩

include P G in
theorem below (S : Finset σ) : Below U r S S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => intro m k j x hk;rw [Finset.card_empty] at hk;omega
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    exact below_insert P G hi (model_exists P G S).some ih

include P G in
theorem vanish_below [Fintype B] (h : n < Fintype.card σ) :
    Subsingleton (LocalCohomology U n j) := by
  suffices hz : ∀ z : LocalCohomology U n j, z = 0 from
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro z
  obtain ⟨x,rfl⟩ := cls_surjective U n j z
  obtain ⟨m,hm⟩ := closed_of_cycle P x.property
  exact zero_of_boundary P G (below P G Finset.univ (by rw [Finset.card_univ];exact h) hm)

end CharTwo.Vertex.Duality
