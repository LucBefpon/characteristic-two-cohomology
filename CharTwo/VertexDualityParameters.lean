import CharTwo.VertexDualityEvaluation
import CharTwo.VertexTracePairing

/-!
# Grading on the polynomial normalization and its trace
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    (W : IndexedAlgebra K R ℤ) (e : ι → ℕ)

def ground (K : Type) [Field K] : IndexedAlgebra K K ℤ where
  space j := {
    carrier := {a | a ≠ 0 → j = 0}
    zero_mem' := fun h => (h rfl).elim
    add_mem' := fun {x y} hx hy h => by
      by_cases he : x = 0
      · exact hy (by simpa only [he,zero_add] using h)
      exact hx he
    smul_mem' := fun _ _ hx h => hx (fun e => h (by rw [e,smul_zero])) }
  one := fun _ => rfl
  mul := by
    intro i j x y hx hy h
    rw [hx (left_ne_zero_of_mul h),hy (right_ne_zero_of_mul h),add_zero]

def groundInternal (K : Type) [Field K] : Internal (ground K) where
  proj j := if j = 0 then AddMonoidHom.id K else 0
  homogeneous := by
    intro j x h
    by_contra he
    rw [ite_eq_right he] at h
    exact h rfl
  on_pure := by
    intro j x hx i
    by_cases he : x = 0
    · simp [he]
    rw [hx he]
    split <;> rfl
  decompose x := ⟨{0},by simp⟩
  multiply := (ground K).mul
  scalar _ := fun _ => rfl
  positive h hx := by_contra fun e => h.ne (hx e)

abbrev parameters (K σ : Type) [Field K] (d : ℕ) :=
  weighted (ground K) (fun _ : σ => d)

abbrev polynomials (K σ : Type) [Field K] (d : ℕ) (e : ι → ℕ) :=
  weighted (parameters K σ d) e

variable {σ B : Type} [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

abbrev paramInternal (K σ : Type) [Field K] (d : ℕ) : Internal (parameters K σ d) :=
  weightedInternal (groundInternal K) _

abbrev polyInternal (K σ : Type) [Field K] (d : ℕ) (e : ι → ℕ) : Internal (polynomials K σ d e) :=
  weightedInternal (paramInternal K σ d) e

omit [Fintype σ] in
theorem parameters_eval {j : ℤ} {f : MvPolynomial σ K} (hf : f ∈ (parameters K σ d).space j)
    (hr : ∀ i, r i ∈ W.space d) : aeval r f ∈ W.space j := by
  refine graded_map (ground K) _ W hf (aeval r).toRingHom ?_ (fun i => by
    change aeval r (X i) ∈ _
    rw [aeval_X]
    exact hr i)
  intro i a ha
  change aeval r (C a) ∈ _
  rw [aeval_C]
  by_cases he : a = 0
  · rw [he,map_zero]; exact Submodule.zero_mem _
  rw [ha he,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ W.one

variable {W}
    (N : Internal W) (F : Vertex.Free.Presentation K (fun j a => a ∈ W.space j) d w r g)

include N in
theorem coord_homogeneous (b : B) {x : R} {j : ℤ} (hx : x ∈ W.space j) :
    F.coord b x ∈ (parameters K σ d).space (j-w b) := by
  intro a ha
  rw [wt_const,Nat.cast_mul]
  have h := F.coord_grade N hx b a ha
  omega

end
end CharTwo.Canonical.Ambient
