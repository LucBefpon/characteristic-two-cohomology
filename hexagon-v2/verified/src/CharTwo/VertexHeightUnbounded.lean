import CharTwo.VertexHeightGenerators
import CharTwo.VertexHeightPairing

/-!
# Lifting a homogeneous basis with no numerical restriction on its shifts

A coarse filtration bound by the maximum shift suffices to construct
ordinary polynomial coordinates on the filtered ring. The exact bound
on each individual coefficient then follows by taking the highest
symbols of a proposed expansion. This avoids any numerical restriction
on the grading used for transfer of self-injective dimension.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {H : ℤ → C → Prop} {J : Increasing K R}
    {E : Height K J H}

theorem coefficient_bound {w : I → ℕ} {v : I → C} {u : I → R}
    (h : ∀ i, E.A.Rep (w i) (v i) (u i)) (hv : LinearIndependent K v)
    (S : Finset I) (c : I → K) {n : ℕ} (hm : (∑ i ∈ S, c i • u i) ∈ J.space n)
    (k : I) (hk : n < w k) : k ∈ S → c k = 0 := by
  classical
  intro hks
  by_contra hn
  let T := S.filter fun i => c i ≠ 0
  have hkt : k ∈ T := Finset.mem_filter.mpr ⟨hks,hn⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T w ⟨k,hkt⟩
  let b (i : I) := if w i = w j then c i else 0
  have hr (i : I) (hi : i ∈ T) : E.A.Rep (w j) (b i • v i) (c i • u i) := by
    by_cases he : w i = w j
    · rw [show b i = c i from ite_eq_left he,← he]
      exact (h i).smul _
    rw [show b i = 0 from ite_eq_right he,zero_smul]
    exact ((h i).smul (c i)).lower (by exact_mod_cast lt_of_le_of_ne (hmax i hi) he)
  have hz : (∑ i ∈ T, c i • u i) = ∑ i ∈ S, c i • u i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hi'
    have hc : c i = 0 := by_contra (fun he => hi' (Finset.mem_filter.mpr ⟨hi,he⟩))
    rw [hc,zero_smul]
  have hs := hmax k hkt
  have he := (Associated.Rep.sum hr).zero_of_lower
    (by rw [hz];exact J.mono (by omega) hm)
  have hc := linearIndependent_iff'.mp hv T b he j hj
  rw [show b j = c j from ite_eq_left rfl] at hc
  exact (Finset.mem_filter.mp hj).2 hc

namespace Lifts

variable [Fintype σ] [Fintype B] {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C}
    {s : σ → R} {u : B → R} (U : E.Lifts d w r g s u)

/-- Ordinary polynomial coordinates with a uniform filtration allowance
for every basis element. The true individual shifts are retained in
the equivalence proved below. -/
abbrev Coarse (J : Increasing K R) (d : ℕ) (w : B → ℕ) (s : σ → R) (u : B → R) : Prop :=
  Presentation K (fun q x => x ∈ J.space (q + ((Finset.univ.sup w : ℕ) : ℤ))) d (fun _ => 0) s u

include U in
theorem coarse (G : Grading (algebraMap K C) H) (hd : 0 < d)
    (hr : ∀ i, H d (r i)) (hg : ∀ i, H (w i) (g i))
    (hi : LinearIndependent K (word r g)) (hs : Submodule.span K (Set.range (word r g)) = ⊤) :
    Coarse J d w s u := by
  refine ⟨hd,fun _ => ?_,fun i => ?_,fun j => ?_,E.independent U.term hi,
    E.spans G U.term (word_grade G hr hg) hs⟩
  · rw [Nat.cast_zero]
    exact mul_nonneg (by omega) (by omega)
  · exact J.mono (by omega) (U.parameter i).choose
  have := Finset.le_sup (f := w) (Finset.mem_univ j)
  exact J.mono (by omega) (U.generator j).choose

variable (Q : Coarse J d w s u) (hi : LinearIndependent K (word r g))

include U hi in
theorem exact_bound {n : ℕ} {x : R} :
    x ∈ J.space n ↔ ∀ k : Key σ B, n < weight d w k → Q.basis.repr x k = 0 := by
  have he := Q.basis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply] at he
  simp only [Q.basis_eq] at he
  constructor
  · intro hx k hk
    by_contra hn
    have hm : (∑ i ∈ (Q.basis.repr x).support, Q.basis.repr x i • word s u i) ∈ J.space n :=
      by rwa [← he] at hx
    exact hn (coefficient_bound U.term hi _ _ hm k hk (Finsupp.mem_support_iff.mpr hn))
  intro hx
  rw [← he]
  apply Submodule.sum_mem
  intro k hk
  have h : weight d w k ≤ n := le_of_not_gt (fun hn => Finsupp.mem_support_iff.mp hk (hx k hn))
  exact Submodule.smul_mem _ _ (J.mono (by exact_mod_cast h) (U.term k).choose)

include U Q hi in
theorem finite_stage (n : ℕ) : Module.Finite K (J.space n) := by
  let f := weight (σ := σ) d w
  let V := space K f n (word s u)
  let : Finite (Slice f n) := finite_slice Q.pos w _
  let : Module.Finite K V := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  intro x hx
  rw [← Q.basis.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro k hk
  have h : weight d w k ≤ n := le_of_not_gt (fun hn =>
    Finsupp.mem_support_iff.mp hk ((U.exact_bound Q hi).mp hx k hn))
  apply Submodule.smul_mem
  rw [Q.basis_eq]
  exact Submodule.subset_span ⟨(⟨k,h⟩ : Slice f n),rfl⟩

include U hi in
theorem preserves_stage {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b)
    {n : ℕ} {x : R} (hx : x ∈ J.space n) :
    Q.pairing b τ x ∈ J.space n := by
  apply (U.exact_bound Q hi).mpr
  rintro ⟨j,a⟩ h
  rw [← Q.coord_coeff,Q.pairing_apply,Q.coord_coeff]
  have hm := J.mul hx (U.generator (τ j)).choose
  rw [← Nat.cast_add] at hm
  apply (U.exact_bound Q hi).mp hm
  simp only [weight] at h ⊢
  have := ht j
  omega

include U hi in
theorem onto_pairing [IsDomain R] {b : B} {τ : B ≃ B}
    (ht : ∀ j, w j + w (τ j) = w b) :
    Function.Surjective (Q.pairing b τ) := by
  intro y
  obtain ⟨m,hm⟩ := J.exhaustive y
  let n := m.toNat
  have hy : y ∈ J.space n := J.mono (by unfold n;omega) hm
  let := U.finite_stage Q hi n
  let L := (Q.pairing b τ).restrict (p := J.space n) (q := J.space n)
    (fun _ hx => U.preserves_stage Q hi ht hx)
  have hi : Function.Injective L := by
    intro x z h
    exact Subtype.ext (Q.pairing_injective _ _ (congrArg (fun a : J.space n => a.val) h))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨y,hy⟩
  exact ⟨x.val,congrArg (fun a : J.space n => a.val) hx⟩

end Lifts
end CharTwo.Vertex.Transfer.Height
