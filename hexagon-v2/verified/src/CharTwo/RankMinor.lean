import Mathlib.LinearAlgebra.Matrix.Rank
import CharTwo.BarJacobsonDual

/-!
# Detecting rank with finitely many evaluations

The column index and the set of evaluations can both be infinite.
For a finite-dimensional space, the possible nonzero square minors
have a largest size. It is the dimension if the columns span and the
evaluations separate. This includes the zero-dimensional case.
-/
namespace CharTwo.Rank
noncomputable section
set_option autoImplicit false

variable {K V ι J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] (f : ι → V) (e : J → Module.Dual K V)


/-- Nonvanishing of some square minor of the indicated size. -/
def Minor (m : ι → J → K) (n : ℕ) : Prop :=
  ∃ (c : Fin n → ι) (r : Fin n → J),
    (Matrix.of fun i j => m (c j) (r i)).det ≠ 0

theorem minor_le {n : ℕ} (h : Minor (fun i j => e j (f i)) n) :
    n ≤ Module.finrank K V := by
  obtain ⟨c,r,hd⟩ := h
  let L : V →ₗ[K] Fin n → K := LinearMap.pi (e ∘ r)
  have hi : LinearIndependent K (f ∘ c) :=
    LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

theorem span_evaluations (he : ∀ x, (∀ j, e j x = 0) → x = 0) :
    Submodule.span K (Set.range e) = ⊤ := by
  let free := Module.Free.of_divisionRing K V
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro φ hφ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K V).surjective φ
  rw [he x (fun j => (Submodule.mem_dualAnnihilator _).mp hφ (e j)
      (Submodule.subset_span (Set.mem_range_self j))),map_zero]

theorem minor_finrank (hf : Submodule.span K (Set.range f) = ⊤)
    (he : ∀ x, (∀ j, e j x = 0) → x = 0) :
    Minor (fun i j => e j (f i)) (Module.finrank K V) := by
  let free := Module.Free.of_divisionRing K V
  obtain ⟨c,b,hb⟩ := Jacobson.basis_of_span f hf rfl
  obtain ⟨r,d,hd⟩ := Jacobson.basis_of_span e (span_evaluations e he)
    (show Module.finrank K (Module.Dual K V) = Module.finrank K V from
      @Subspace.dual_finrank_eq K V _ _ _)
  let L : V →ₗ[K] Fin (Module.finrank K V) → K := LinearMap.pi (e ∘ r)
  have inj : Function.Injective L := by
    intro x y h
    apply (Module.evalEquiv K V).injective
    apply d.ext
    intro j
    rw [hd]
    exact congrFun h j
  refine ⟨c,r,?_⟩
  refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp ?_)
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  have eq : f ∘ c = ⇑b := funext fun i => (hb i).symm
  change LinearIndependent K (L ∘ (f ∘ c))
  rw [eq]
  exact b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr inj)

/-- Nonvanishing of a minor over the function field can be detected on
a dense set of field-valued points. The single-map case also transports
witnesses in the other direction. -/
theorem specialize {R L T : Type*} [CommRing R] [Field L]
    (m : ι → J → R) (g : R →+* L) (φ : T → R →+* K)
    (sep : ∀ a, g a ≠ 0 → ∃ t, φ t a ≠ 0) {n : ℕ}
    (h : Minor (fun i j => g (m i j)) n) :
    ∃ t, Minor (fun i j => φ t (m i j)) n := by
  obtain ⟨c,r,hd⟩ := h
  let M := Matrix.of fun i j => m (c j) (r i)
  obtain ⟨t,ht⟩ := sep M.det (by rw [RingHom.map_det]; exact hd)
  rw [RingHom.map_det] at ht
  exact ⟨t,c,r,ht⟩

theorem Minor.reindex {m : ι → J → K} {n : ℕ} (i : ι → ι) (j : J → J)
    (h : Minor (fun a b => m (i a) (j b)) n) : Minor m n := by
  obtain ⟨c,r,hd⟩ := h
  exact ⟨i ∘ c,j ∘ r,hd⟩

end
end CharTwo.Rank
