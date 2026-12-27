import Char2AtlasSheafEquiv

/-!
Transfer of arbitrary additive Frobenius-linear sheaf maps, including
uniqueness from the base coordinates and intrinsic ideal compatibility.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {U V O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}

structure FMap (P : GivenSheaf K E Y) where
  app : ∀ U, P.obj U →+ P.obj U
  natural : ∀ {U V} (i : V ≤ U) (s : P.obj U), P.res i (app U s) = app V (P.res i s)
  linear : ∀ U, FLinear 1 (app U)

/-- Vanishing at every point of the subset expressed just by failure
to be a unit on any open neighborhood. -/
def Vanishes (Z : Set Y) (s : P.obj U) : Prop :=
  ∀ x : U, x.val ∈ Z → ¬∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U), IsUnit (P.res i s)

def FMap.Stable (σ : P.FMap) (Z : Set Y) : Prop :=
  ∀ U (s : P.obj U), Vanishes Z s → Vanishes Z (σ.app U s)

namespace Cover
variable [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

def transfer (σ : Operator P.stalks 1) : P.FMap where
  app U := (a.equiv U).symm.toAlgHom.toAddMonoidHom.comp
    ((σ.app U).comp (a.equiv U).toAlgHom.toAddMonoidHom)
  natural := by
    intro U V i s
    change P.res i ((a.equiv U).symm (σ.app U (a.equiv U s))) =
      (a.equiv V).symm (σ.app V (a.equiv V (P.res i s)))
    rw [a.symm_natural, σ.natural, a.natural]
  linear U x y := by
    let m := a.equiv U
    change m.symm (σ.app U (m (x ^ (2 ^ 1) * y))) = x * m.symm (σ.app U (m y))
    rw [map_mul, map_pow, σ.linear, map_mul, AlgEquiv.symm_apply_apply]

theorem transfer_apply (σ : Operator P.stalks 1) (s : P.obj U) :
    a.equiv U ((a.transfer σ).app U s) = σ.app U (a.equiv U s) :=
  (a.equiv U).apply_symm_apply _

def realize (τ : P.FMap) : Operator P.stalks 1 where
  app U := (a.equiv U).toAlgHom.toAddMonoidHom.comp
    ((τ.app U).comp (a.equiv U).symm.toAlgHom.toAddMonoidHom)
  natural := by
    intro U V i s
    change restrict i (a.equiv U (τ.app U ((a.equiv U).symm s))) =
      a.equiv V (τ.app V ((a.equiv V).symm (restrict i s)))
    rw [← a.natural, τ.natural, a.symm_natural]
  linear U x y := by
    let m := a.equiv U
    change m (τ.app U (m.symm (x ^ (2 ^ 1) * y))) = x * m (τ.app U (m.symm y))
    rw [map_mul, map_pow, τ.linear, map_mul, AlgEquiv.apply_symm_apply]

theorem realize_apply (τ : P.FMap) (s : P.obj U) :
    (a.realize τ).app U (a.equiv U s) = a.equiv U (τ.app U s) := by
  change a.equiv U (τ.app U ((a.equiv U).symm (a.equiv U s))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem unit_iff (s : P.obj U) (x : U) :
    IsUnit (germ P.stalks x (a.equiv U s)) ↔
      ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U), IsUnit (P.res i s) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_right_inv
    obtain ⟨V, hvx, t, ht⟩ := v.property
    refine ⟨U ⊓ V, ⟨x.property, hvx⟩, inf_le_left,
      IsUnit.of_mul_eq_one (P.res inf_le_right t) ?_⟩
    have hne : (↑(U ⊓ V) : Set Y).Nonempty := ⟨x.val, x.property, hvx⟩
    apply a.gen_injective hne
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) (P.compat inf_le_left hne s)
      ((P.compat inf_le_right hne t).trans ht)).trans (congrArg Subtype.val hv)
  · rintro ⟨W, hw, i, h⟩
    have ht := h.map (a.equiv W)
    rw [a.natural] at ht
    exact ht.map (germ P.stalks ⟨x.val, hw⟩)

variable [∀ y, IsLocalRing (P.stalks y)]

theorem vanishes_iff (Z : Set Y) (s : P.obj U) :
    Vanishes Z s ↔ a.equiv U s ∈ vanishing P.stalks Z U := by
  rw [mem_vanishing]
  unfold Vanishes
  apply forall_congr'
  intro x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, a.unit_iff]

theorem stable (σ : Operator P.stalks 1) (Z : Set Y) (h : Preserves σ Z) :
    (a.transfer σ).Stable Z := by
  intro U s hs
  rw [a.vanishes_iff, a.transfer_apply]
  exact h _ _ ((a.vanishes_iff Z s).mp hs)

end Cover
end
end Char2Atlas.GivenSheaf
