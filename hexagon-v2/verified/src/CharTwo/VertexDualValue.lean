import CharTwo.VertexDualTrace

/-!
# A functional on actual local cohomology

Compute a cycle's value from any sufficiently large separate power of
the parameters. A difference of two representatives gives a residue
in the power ideal. This gives uniqueness and descent to the quotient
without any countability or finite-dimensionality hypotheses on the
coinduced resolution.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {j : ℤ} {x : R} {z y : Term K R n} {c e : K}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (M : Model U r Finset.univ d n) (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) (b : B)

/-- The eventual trace of any representative of a class. -/
def Value (j : ℤ) (z : Term K R n) (c : K) : Prop :=
  ∃ l : ℕ, ∀ m ≥ l, ∃ x ∈ U.space (j+shift d m n),
    z - M.rep m x ∈ boundary U r Finset.univ m n j ∧ trace P b m x = c

namespace Value

variable {M P b}

theorem unique (hz : Value M P b j z c) (hy : Value M P b j z e) : c = e := by
  obtain ⟨l,hl⟩ := hz
  obtain ⟨k,hk⟩ := hy
  let m := l+k+1
  obtain ⟨x,hx,hb,rfl⟩ := hl m (by unfold m;omega)
  obtain ⟨y,hy,ha,rfl⟩ := hk m (by unfold m;omega)
  have h := (boundary U r Finset.univ m n j).sub_mem ha hb
  rw [sub_sub_sub_cancel_left,← map_sub] at h
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact trace_zero P b (by unfold m;omega) ((M.kernel (Submodule.sub_mem _ hx hy)).mp h)

theorem add (hz : Value M P b j z c) (hy : Value M P b j y e) :
    Value M P b j (z+y) (c+e) := by
  obtain ⟨l,hl⟩ := hz
  obtain ⟨k,hk⟩ := hy
  refine ⟨max l k,fun m hm => ?_⟩
  obtain ⟨x,hx,hb,rfl⟩ := hl m (le_trans (le_max_left _ _) hm)
  obtain ⟨t,ht,ha,rfl⟩ := hk m (le_trans (le_max_right _ _) hm)
  refine ⟨x+t,Submodule.add_mem _ hx ht,?_,map_add _ _ _⟩
  rw [map_add,add_sub_add_comm]
  exact Submodule.add_mem _ hb ha

theorem smul (hz : Value M P b j z c) (a : K) : Value M P b j (a • z) (a • c) := by
  obtain ⟨l,hl⟩ := hz
  refine ⟨l,fun m hm => ?_⟩
  obtain ⟨x,hx,hb,rfl⟩ := hl m hm
  refine ⟨a • x,Submodule.smul_mem _ _ hx,?_,map_smul _ _ _⟩
  rw [map_smul,← smul_sub]
  exact Submodule.smul_mem _ _ hb

theorem zero (hz : z ∈ boundary U r Finset.univ m n j) : Value M P b j z 0 := by
  refine ⟨m,fun k hk => ⟨0,Submodule.zero_mem _,?_,map_zero _⟩⟩
  rw [map_zero,sub_zero]
  exact boundary_mono hk hz

end Value

variable [Fintype B]

include G in
theorem value_of_stage (hm : 0 < m) (hx : x ∈ U.space (j+shift d m n))
    (hb : z - M.rep m x ∈ boundary U r Finset.univ m n j) :
    Value M P b j z (trace P b m x) := by
  refine ⟨m,fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact ⟨x,hx,hb,rfl⟩
  | succ k hk ih =>
    obtain ⟨a,ha,ht,he⟩ := ih
    refine ⟨_,advance_degree P G M.card ha,?_,(trace_advance P b (hm.trans_le hk) _).trans he⟩
    have h := (boundary U r Finset.univ (k+1) n j).add_mem
      (boundary_mono (Nat.le_succ k) ht) (M.advance ha)
    rwa [sub_add_sub_cancel] at h

include G in
theorem value_exists (z : cycles U n j) : ∃ c : K, Value M P b j z.val c := by
  obtain ⟨m,hm⟩ := closed_of_cycle P z.property
  obtain ⟨x,hx,hb⟩ := M.onto (closed_mono (Nat.le_succ _) hm)
  exact ⟨_,value_of_stage M P G b (Nat.succ_pos _) hx hb⟩

def form (j : ℤ) : cycles U n j →ₗ[K] K where
  toFun z := (value_exists M P G b z).choose
  map_add' z y := (value_exists M P G b (z+y)).choose_spec.unique
    ((value_exists M P G b z).choose_spec.add (value_exists M P G b y).choose_spec)
  map_smul' a z := (value_exists M P G b (a • z)).choose_spec.unique
    ((value_exists M P G b z).choose_spec.smul a)

theorem value_form (z : cycles U n j) : Value M P b j z.val (form M P G b j z) :=
  (value_exists M P G b z).choose_spec

def functional (j : ℤ) : Module.Dual K (LocalCohomology U n j) :=
  (boundaries U n j).liftQ (form M P G b j) (by
    intro z hz
    obtain ⟨m,hm⟩ := boundary_of_zero P z ((Submodule.Quotient.mk_eq_zero _).mpr hz)
    exact (value_form M P G b z).unique (Value.zero hm))

theorem functional_rep (hm : 0 < m) (hx : x ∈ U.space (j+shift d m n)) (z : cycles U n j)
    (hb : z.val - M.rep m x ∈ boundary U r Finset.univ m n j) :
    functional M P G b j (cls U n j z) = trace P b m x :=
  (value_form M P G b z).unique (value_of_stage M P G b hm hx hb)

end CharTwo.Vertex.Duality
