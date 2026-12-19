import CharTwo.PolynomialComparison
import CharTwo.BarComoduleRestriction

/-!
# First-kernel invariants equal Lie invariants

This is the group-scheme statement for every rational representation,
without finiteness on the representation and without smoothness of the
affine group. The first-kernel condition is equality in the tensor product
with the first-kernel coordinate ring, including its nilpotents.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    (G : AffineGroup K A)

/-- The comodule presentation also applies to arbitrary affine groups. -/
abbrev Representation (M : Type) [AddCommGroup M] [Module K M] := Comodule G M

variable {G}

/-- Evaluation of an ordered monomial in any representation of the dual. -/
theorem kills_words {ι V : Type} [NonUnitalRing V] (v : ι → V)
    (T : V → Module.End K M) (hm : ∀ x y, T (x*y) = T x * T y)
    {m : M} (h : ∀ i, T (v i) m = 0) (l : List ι) (hl : l ≠ []) :
    T (Bar.mulList v l) m = 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons i l ih =>
    by_cases he : l = []
    · subst l
      rw [Bar.mulList_single, h]
    · rw [Bar.mulList_cons v i l he, hm, mul_apply_eq_comp, ih he, map_zero]

variable [CharP K 2] [Algebra.FiniteType K A]

/-- No semisimplicity statement enters here. The augmentation ideal is
spanned by nonempty words in the images of tangent vectors. -/
theorem dist_fixed_iff (T : G.Dist →ₐ[K] Module.End K M) (m : M) :
    (∀ u : G.Dist, T u m = G.aug u • m) ↔ ∀ x : G.lie, T (G.generator x).val m = 0 := by
  constructor
  · intro h x
    rw [h, show G.aug (G.generator x).val = 0 from (G.generator x).property, zero_smul]
  · intro h u
    have van : ∀ v : G.Aug, T v.val m = 0 := by
      intro v
      have hv : v ∈ Submodule.span K (Set.range G.pbw.basis) := by rw [Module.Basis.span_eq]; trivial
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hv
        rw [G.pbw.on_basis]
        exact kills_words G.model.v (fun z => T z.val) (fun x y => map_mul _ _ _)
          (fun i => h (G.lieBasis i)) a.letters a.ne_nil
      | zero => exact (congrArg (fun f : Module.End K M => f m) (map_zero T)).trans rfl
      | add v w _ _ hv hw =>
        change T (v.val + w.val) m = _
        rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
      | smul c v _ hv =>
        change T (c • v.val) m = _
        rw [map_smul, LinearMap.smul_apply, hv, smul_zero]
    have hz : G.aug (u - G.aug u • (1 : G.Dist)) = 0 := by
      rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
    have he : T (u - G.aug u • (1 : G.Dist)) m = 0 := van ⟨_, hz⟩
    rwa [map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at he

namespace Representation
variable (V : G.Representation M)

/-- Scheme-theoretic invariance, via restriction of the comodule. -/
def FirstFixed (m : M) : Prop :=
  TensorProduct.map LinearMap.id G.π.toLinearMap (V.coact m) = m ⊗ₜ[K] (1 : G.First)

/-- All infinitesimal generators act as zero. -/
def LieFixed (m : M) : Prop := ∀ x : G.lie, V.action x.val m = 0

theorem fixed_iff_dist (m : M) :
    FirstFixed V m ↔ ∀ u : G.Dist, V.action (G.firstInclusion.dual u) m = G.aug u • m := by
  let := G.finite_first
  let W := pullRep G.firstInclusion V
  have he (u : G.Dist) :
      Bar.FiniteGroup.slice u.lin (W.coact m) = V.action (G.firstInclusion.dual u) m := by
    change W.action u m = _
    rw [show W = pullRep G.firstInclusion V from rfl, pullRep_action]
  have hw : FirstFixed V m ↔ W.coact m = m ⊗ₜ[K] (1 : G.First) := by
    rw [show W = pullRep G.firstInclusion V from rfl, pullRep_coact]
    rfl
  rw [hw]
  constructor
  · intro h u
    rw [← he, h, slice_simple]
    rfl
  · intro h
    apply slice_separates
    intro u
    exact (he (Dual.ofLin _ u)).trans ((h _).trans (slice_simple u m 1).symm)

/-- Universal invariants lemma, including nonreduced first kernels. -/
theorem fixed_iff_lie (m : M) : FirstFixed V m ↔ LieFixed V m := by
  rw [fixed_iff_dist]
  have e (x : G.lie) : G.firstInclusion.dual (G.generator x).val = x.val :=
    Dual.ext (fun a => G.generator_π x a)
  change (∀ u : G.Dist, (V.action.comp G.firstInclusion.dual) u m = _) ↔ _
  rw [dist_fixed_iff]
  simp only [AlgHom.comp_apply, e]
  rfl

end Representation
end
end CharTwo.AffineGroup
