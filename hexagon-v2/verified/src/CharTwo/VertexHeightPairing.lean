import CharTwo.VertexHeightBasis

/-!
# The lifted multiplication pairing preserves each finite height step

The lifted basis identifies filtration membership with the vanishing
of every coordinate of larger weight. After reversing symmetric shifts
the multiplication pairing preserves these finite-dimensional stages.
Its injectivity in a domain then gives surjectivity on every stage.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Height.Lifts

open Free Regular
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {H : ℤ → C → Prop} {J : Increasing K R}
    {E : Height K J H} {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}
    (U : E.Lifts d w r g s u) [Fintype σ] (P : Presentation K H d w r g)
    (G : Grading (algebraMap K C) H)

theorem coordinates (x : C) :
    (U.presentation P G).basis.repr ((U.choice P G).lift x) = P.basis.repr x := by
  let Q := U.presentation P G
  have h : Q.basis.repr.toLinearMap.comp (U.choice P G).lift = P.basis.repr.toLinearMap := by
    apply P.basis.ext
    intro k
    change Q.basis.repr ((U.choice P G).equiv (P.basis k)) = P.basis.repr (P.basis k)
    rw [P.basis.repr_self,P.basis_eq,U.equiv_word,← Q.basis_eq,Q.basis.repr_self]
  exact DFunLike.congr_fun h x

theorem mem_iff {n : ℕ} {x : R} :
    x ∈ J.space n ↔ ∀ k : Key σ B, n < weight d w k → (U.presentation P G).basis.repr x k = 0 := by
  let Q := U.presentation P G
  constructor
  · obtain ⟨y,rfl⟩ := (U.choice P G).surjective x
    intro hx k hk
    have h := (U.choice P G).no_higher hx _ hk
    rw [E.projection G] at h
    have he := P.project_repr G (weight d w k) y k
    rw [h,map_zero,ite_eq_left rfl] at he
    rw [U.coordinates]
    exact he.symm
  intro hx
  rw [← Q.basis.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro k hk
  have h : weight d w k ≤ n :=
    le_of_not_gt (fun hn => Finsupp.mem_support_iff.mp hk (hx k hn))
  apply Submodule.smul_mem
  rw [Q.basis_eq]
  exact J.mono (by exact_mod_cast h) (U.term k).choose

variable [Fintype B]

include U P G in
theorem finite (n : ℕ) : Module.Finite K (J.space n) := by
  let Q := U.presentation P G
  let f := weight (σ := σ) d w
  let V := space K f n (word s u)
  let : Finite (Slice f n) := finite_slice P.pos w _
  let : Module.Finite K V := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  intro x hx
  rw [← Q.basis.linearCombination_repr x,Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro k hk
  have h : weight d w k ≤ n := le_of_not_gt (fun hn =>
    Finsupp.mem_support_iff.mp hk ((U.mem_iff P G).mp hx k hn))
  apply Submodule.smul_mem
  rw [Q.basis_eq]
  exact Submodule.subset_span ⟨(⟨k,h⟩ : Slice f n),rfl⟩

theorem pairing_mem {b : B} {τ : B ≃ B} (ht : ∀ j, w j + w (τ j) = w b)
    {n : ℕ} {x : R} (hx : x ∈ J.space n) :
    (U.presentation P G).pairing b τ x ∈ J.space n := by
  apply (U.mem_iff P G).mpr
  rintro ⟨j,a⟩ h
  let Q := U.presentation P G
  rw [← Q.coord_coeff,Q.pairing_apply,Q.coord_coeff]
  have hm := J.mul hx (U.generator (τ j)).choose
  rw [← Nat.cast_add] at hm
  apply (U.mem_iff P G).mp hm
  simp only [weight] at h ⊢
  have := ht j
  omega

theorem pairing_surjective [IsDomain R] {b : B} {τ : B ≃ B}
    (ht : ∀ j, w j + w (τ j) = w b) :
    Function.Surjective ((U.presentation P G).pairing b τ) := by
  intro y
  obtain ⟨m,hm⟩ := J.exhaustive y
  let n := m.toNat
  have hy : y ∈ J.space n := J.mono (by unfold n;omega) hm
  let := U.finite P G n
  let Q := U.presentation P G
  let L := (Q.pairing b τ).restrict (p := J.space n) (q := J.space n)
    (fun _ hx => U.pairing_mem P G ht hx)
  have hi : Function.Injective L := by
    intro x z h
    exact Subtype.ext (Q.pairing_injective _ _ (congrArg (fun a : J.space n => a.val) h))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨y,hy⟩
  exact ⟨x.val,congrArg (fun a : J.space n => a.val) hx⟩

end CharTwo.Vertex.Transfer.Height.Lifts
