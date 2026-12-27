import CharTwo.AdicAction

/-!
# Rational equivariance of the intrinsic symbol formula

The action on the associated graded is specified on every term of every
filtration ideal, with arbitrary linear functionals on the group algebra.
The comparison therefore intertwines coactions, including over finite fields.
-/
namespace CharTwo.AffineGroup
open Symbol
open Frontier.Tate (fixedRing)
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (s : G.Smooth)

include s in
theorem cup_graded {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) (u : G.Dual) :
    G.cupAction.rep.action u x ∈ G.Hq q := by
  obtain ⟨a, ha, he⟩ := G.polyD.mem_piece.mp ((G.comparison_mem_iff _ _).mpr hx)
  have eq : G.cupClass a = x := G.comparison.injective ((G.cupClass_compare a).trans he)
  rw [← eq, cup_action_cls, ← G.comparison_mem_iff, cupClass_compare]
  exact G.polyD.mem_piece.mpr ⟨_, by rw [G.cycle_action_val]; exact G.adjoint_graded s ha u, rfl⟩

include s in
theorem fixed_filtered {q : ℕ} {a : fixedRing G.σ.toRingHom} (h : a.val ∈ G.m ^ q)
    (u : G.Dual) : (G.fixedAction.rep.action u a).val ∈ G.m ^ q := by
  rw [fixed_action_val]
  exact G.conjugation_filtered s h u

include s in
theorem tate_filtered {q : ℕ} {x : G.T} (hx : x ∈ G.F q) (u : G.Dual) :
    G.tateAction.rep.action u x ∈ G.F q := by
  obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
  rw [tate_action_cls]
  exact cls_mem_F (G.fixed_filtered s ha u)

theorem initialClass_action {q : ℕ} (a : fixedRing G.σ.toRingHom) (h : a.val ∈ G.m ^ q)
    (u : G.Dual) :
    G.initialClass s (G.fixedAction.rep.action u a) (G.fixed_filtered s h u) =
      G.cupAction.rep.action u (G.initialClass s a h) := by
  change G.cupClass _ = G.cupAction.rep.action u (G.cupClass (G.initialCycle s a h))
  rw [cup_action_cls]
  apply congrArg G.cupClass
  apply Subtype.ext
  rw [G.cycle_action_val]
  have he := (G.initial_action s h u).choose_spec
  change G.initial s (G.fixedAction.rep.action u a).val _ = _
  exact (congrArg (G.adicIso s) (term_congr (adic G.m) (G.fixed_action_val u a))).trans he

/-- Specification of the induced action on the associated graded. -/
def InducedGrAction (X : G.AlgebraAction G.GrT) : Prop :=
  ∀ (q : ℕ) (x : G.T) (hx : x ∈ G.F q) (u : G.Dual),
    ∃ hu : G.tateAction.rep.action u x ∈ G.F q,
      X.rep.action u (term G.F q x hx) = term G.F q _ hu

variable {G s}

namespace SymbolIso
variable (e : G.SymbolIso s)

theorem formula_action {q : ℕ} {x : G.T} (hx : x ∈ G.F q) (u : G.Dual) :
    e.equiv (term G.F q _ (G.tate_filtered s hx u)) =
      G.cupAction.rep.action u (e.equiv (term G.F q x hx)) := by
  obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
  refine (congrArg e.equiv (term_congr G.F (hb := cls_mem_F (G.fixed_filtered s ha u))
    (G.tate_action_cls u a))).trans ?_
  rw [e.formula q _ (G.fixed_filtered s ha u), e.formula q a ha, initialClass_action]

/-- There is a rational action inducing the original coefficient action
in every grade, and the canonical comparison is rationally equivariant. -/
theorem rational :
    ∃ X : G.AlgebraAction G.GrT, G.InducedGrAction X ∧
      X.Equivariant G.cupAction e.equiv.toAlgHom := by
  obtain ⟨X, hX⟩ := AlgebraAction.exists_of_injective G.cupAction e.equiv.toAlgHom
    e.equiv.injective (fun u b => e.equiv.surjective _)
  refine ⟨X, ?_, hX⟩
  intro q x hx u
  refine ⟨G.tate_filtered s hx u, e.equiv.injective ?_⟩
  exact (AlgebraAction.Equivariant.on_rep hX u _).symm.trans (e.formula_action hx u).symm

end SymbolIso

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem InducedGrAction.unique {X Y : G.AlgebraAction G.GrT} (h : G.InducedGrAction X)
    (k : G.InducedGrAction Y) : X.ρ = Y.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  change X.rep.action (Dual.ofLin G u) z = Y.rep.action (Dual.ofLin G u) z
  induction z using gr_induction G.F with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, hz, hw, map_add]
  | hom n x hx =>
    obtain ⟨_, he⟩ := h n x hx (Dual.ofLin G u)
    obtain ⟨_, ke⟩ := k n x hx (Dual.ofLin G u)
    exact he.trans ke.symm

end
end CharTwo.AffineGroup
