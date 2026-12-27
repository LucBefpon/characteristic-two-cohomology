import CharTwo.VertexDualAdvance
import CharTwo.VertexGorenstein

/-!
# The union of the power-annihilated complexes is the support complex

The irrelevant ideal and the parameter ideal have the same radical.
Consequently an actual homogeneous cycle or boundary in the canonical
resolution belongs to some finite power stage, and conversely.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {j : ℤ} {x : Term K R n}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g) (G : Grading (algebraMap K R) (Degree U))

include P in
theorem parameter_irrelevant (i : σ) : r i ∈ irrelevant U :=
  Ideal.subset_span (s := {a | ∃ j : ℤ, 0 < j ∧ a ∈ U.space j})
    ⟨d,by exact_mod_cast P.pos,P.parameter i⟩

include P in
theorem stage_of_supported (hx : x ∈ supported U n j) :
    ∃ m, x ∈ stage U r Finset.univ m n j := by
  obtain ⟨p,hp⟩ := hx.2
  exact ⟨p,hx.1,fun i _ => hp _ (Ideal.pow_mem_pow (parameter_irrelevant P i) _)⟩

include P in
theorem closed_of_cycle (hx : x ∈ cycles U n j) :
    ∃ m, x ∈ closed U r Finset.univ m n j := by
  obtain ⟨m,hm⟩ := stage_of_supported P hx.1
  exact ⟨m,mem_closed.mpr ⟨hm,((mem_cycles U).mp hx).2⟩⟩

include P in
theorem boundary_of_zero (z : cycles U n j) (hz : cls U n j z = 0) :
    ∃ m, z.val ∈ boundary U r Finset.univ m n j := by
  obtain ⟨y,hy,he⟩ := (cls_zero_iff U z).mp hz
  cases n with
  | zero =>
    rw [incoming_zero,Submodule.mem_bot] at hy
    rw [hy,map_zero] at he
    exact ⟨0,by rw [← he];exact Submodule.zero_mem _⟩
  | succ n =>
    rw [incoming_succ] at hy
    obtain ⟨m,hm⟩ := stage_of_supported P hy
    exact ⟨m,mem_boundary.mpr ⟨y,hm,he⟩⟩

variable [Fintype B]

include P G in
theorem radical (m : ℕ) : irrelevant U ≤ (powerIdeal r Finset.univ m).radical := by
  have hle : generated r Finset.univ ≤ (powerIdeal r Finset.univ m).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact ⟨m,generator_mem (fun i => r i^m) (Finset.mem_univ i)⟩
  apply Ideal.span_le.mpr
  rintro a ⟨k,hk,ha⟩
  exact ((Ideal.radical_mono hle).trans (Ideal.radical_idem _).le) (P.positive_radical G ha hk)

include P G in
theorem supported_of_stage (hx : x ∈ stage U r Finset.univ m n j) :
    x ∈ supported U n j := by
  let := P.noetherian
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (radical P G m)
    (Ideal.fg_of_isNoetherianRing _)
  refine ⟨hx.1,k,fun a ha => ?_⟩
  obtain ⟨f,he⟩ := generated_sum (r := fun i => r i^m) (hk ha)
  rw [he,Finset.sum_smul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_comm,mul_smul,hx.2 i hi,smul_zero]

include P G in
theorem cycle_of_closed (hx : x ∈ closed U r Finset.univ m n j) :
    x ∈ cycles U n j :=
  (mem_cycles U).mpr ⟨supported_of_stage P G hx.1,(mem_closed.mp hx).2⟩

include P G in
theorem zero_of_boundary {z : cycles U n j}
    (hz : z.val ∈ boundary U r Finset.univ m n j) : cls U n j z = 0 := by
  apply (cls_zero_iff U z).mpr
  cases n with
  | zero =>
    rw [boundary_zero,Submodule.mem_bot] at hz
    exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hz.symm⟩
  | succ n =>
    obtain ⟨y,hy,he⟩ := mem_boundary.mp hz
    exact ⟨y,by rw [incoming_succ];exact supported_of_stage P G hy,he⟩

include P G in
theorem cls_eq {z y : cycles U n j}
    (h : z.val-y.val ∈ boundary U r Finset.univ m n j) : cls U n j z = cls U n j y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact zero_of_boundary P G (z := z-y) h

include P G in
theorem vanish_above [CharP K 2] (h : Fintype.card σ < n) :
    Subsingleton (LocalCohomology U n j) := by
  classical
  suffices hz : ∀ z : LocalCohomology U n j, z = 0 from
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro z
  obtain ⟨x,rfl⟩ := cls_surjective U n j z
  obtain ⟨m,hm⟩ := closed_of_cycle P x.property
  exact zero_of_boundary P G ((fullModel P G).above h hm)

end CharTwo.Vertex.Duality
