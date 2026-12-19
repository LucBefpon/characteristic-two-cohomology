import CharTwo.BarJacobsonBasic

/-!
# Evaluation and normalized partial derivatives

Evaluation at field elements spans the dual of every finite-dimensional
space of additive operators.  A basis of evaluations gives coordinates on
which the dual operators have identity matrix.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {F : Type*} [Field F] (W : Submodule F (F →+ F))

/-- Evaluate an operator on a fixed element of the field. -/
def evaluation (x : F) : Module.Dual F W where
  toFun d := d.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Module.Finite F W]

theorem evaluation_span :
    Submodule.span F (Set.range (evaluation W)) = ⊤ := by
  let f : Module.Free F W := Module.Free.of_divisionRing F W
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro φ hφ
  obtain ⟨d, rfl⟩ := (Module.evalEquiv F W).surjective φ
  have hd : d = 0 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact (Submodule.mem_dualAnnihilator _).mp hφ (evaluation W x)
      (Submodule.subset_span (Set.mem_range_self x))
  rw [hd, map_zero]

theorem basis_of_span {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {A : Type*} (φ : A → V) (hφ : Submodule.span F (Set.range φ) = ⊤)
    {n : ℕ} (hn : Module.finrank F V = n) :
    ∃ x : Fin n → A, ∃ b : Module.Basis (Fin n) F V, ∀ i, b i = φ (x i) := by
  classical
  obtain ⟨S, hs, ht, hi⟩ := exists_linearIndependent F (Set.range φ)
  have hspan : ⊤ ≤ Submodule.span F (Set.range (Subtype.val : S → V)) := by
    rw [Subtype.range_coe, ht, hφ]
  let b := Module.Basis.mk hi hspan
  let : Finite S := hi.finite
  let : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hn)
  choose x hx using fun i : S => hs i.property
  refine ⟨x ∘ e.symm, b.reindex e, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply, Function.comp_apply, hx]
  exact congrFun (Module.Basis.coe_mk hi hspan) (e.symm i)

theorem evaluation_basis :
    ∃ x : Fin (Module.finrank F W) → F,
    ∃ b : Module.Basis (Fin (Module.finrank F W)) F (Module.Dual F W),
      ∀ i, b i = evaluation W (x i) := by
  let f : Module.Free F W := Module.Free.of_divisionRing F W
  have hn : Module.finrank F (Module.Dual F W) = Module.finrank F W :=
    @Subspace.dual_finrank_eq F W _ _ _
  exact basis_of_span (evaluation W) (evaluation_span W) hn

theorem dual_operators :
    ∃ (x : Fin (Module.finrank F W) → F)
      (d : Fin (Module.finrank F W) → F →+ F),
      operators d = W ∧
      (∀ i j, d i (x j) = if j = i then 1 else 0) ∧
      (∀ u ∈ W, (∀ i, u (x i) = 0) → u = 0) := by
  classical
  let f : Module.Free F W := Module.Free.of_divisionRing F W
  obtain ⟨x, b, hb⟩ := evaluation_basis W
  let c := b.dualBasis.map (Module.evalEquiv F W).symm
  refine ⟨x, W.subtype ∘ c, ?_, ?_, ?_⟩
  · unfold operators
    rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · intro i j
    change (Module.evalEquiv F W (c i)) (evaluation W (x j)) = _
    dsimp only [c]
    rw [← hb, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      Module.Basis.dualBasis_apply_self]
  · intro u hu h
    have hh : Module.evalEquiv F W ⟨u, hu⟩ = 0 := by
      apply b.ext
      intro i
      rw [hb]
      exact h i
    exact congrArg Subtype.val ((map_eq_zero_iff _ (Module.evalEquiv F W).injective).mp hh)

end

end CharTwo.Jacobson
