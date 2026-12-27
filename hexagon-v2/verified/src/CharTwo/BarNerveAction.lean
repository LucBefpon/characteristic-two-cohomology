import CharTwo.BarNerveQuotient

/-!
# Conjugation on the regular cohomology quotient
It is uniquely determined on the quotient by the simultaneous
conjugation of all arguments of arbitrary regular cocycles.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

def nerveCycle (u : G.Dual) (z : G.FirstCocycles) : G.FirstCocycles :=
  ⟨G.nerveRepresentation.action u z.val, by
    change G.firstD _ = 0
    rw [← G.nerveRepresentation_d, show G.firstD z.val = 0 from z.prop, map_zero]⟩

@[simp] theorem nerveCycle_val (u : G.Dual) (z : G.FirstCocycles) :
    (G.nerveCycle u z).val = G.nerveRepresentation.action u z.val := rfl

theorem nerveCycle_test (g : G.Point R) (u : R →ₗ[K] K) (z : G.FirstCocycles)
    (l : List (G.firstGroup.Point S)) :
    (G.nerveCycle (Dual.ofLin G (u.comp g.eval.toLinearMap)) z).val.eval l =
      slice u (z.val.eval (l.map (over G.barFirstMap g.eval))) :=
  G.nerveRepresentation_eval g u z.val l

theorem nerveCycle_boundary (u : G.Dual) (z : G.FirstCocycles) (h : G.firstClass z = 0) :
    G.firstClass (G.nerveCycle u z) = 0 := by
  obtain ⟨f,hf⟩ := (Bar.Nerve.cls_zero _ _).mp h
  apply (Bar.Nerve.cls_zero _ _).mpr
  refine ⟨G.nerveRepresentation.action u f, ?_⟩
  exact (G.nerveRepresentation_d u f).symm.trans (congrArg (G.nerveRepresentation.action u) hf)

theorem nerveCycle_bar {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)
    (g : G.Point R) (u : R →ₗ[K] K) (z : G.FirstCocycles) :
    G.nerveRestrict (G.nerveCycle (Dual.ofLin G (u.comp g.eval.toLinearMap)) z) =
      G.barTestCycle b g u (G.nerveRestrict z) :=
  Subtype.ext (G.distributions_conjugate b g u z.val)

theorem regularAction_exists :
    ∃ X : G.AlgebraAction G.FirstRegularH, X.Equivariant G.cupAction G.regularBar.toAlgHom :=
  AlgebraAction.exists_of_injective _ _ G.regularBar.injective
    (fun _ _ => G.regularBar.surjective _)

def regularAction : G.AlgebraAction G.FirstRegularH := G.regularAction_exists.choose

theorem regularBar_equivariant :
    G.regularAction.Equivariant G.cupAction G.regularBar.toAlgHom :=
  G.regularAction_exists.choose_spec

theorem regularAction_bar (u : G.Dual) (x : G.FirstRegularH) :
    G.regularBar (G.regularAction.rep.action u x) = G.cupAction.rep.action u (G.regularBar x) :=
  (AlgebraAction.Equivariant.on_rep G.regularBar_equivariant _ _).symm

theorem regularAction_class_test {β : Type} [Fintype β] (b : Module.Basis β K G.Aug)
    (g : G.Point R) (u : R →ₗ[K] K) (z : G.FirstCocycles) :
    G.regularAction.rep.action (Dual.ofLin G (u.comp g.eval.toLinearMap)) (G.firstClass z) =
      G.firstClass (G.nerveCycle (Dual.ofLin G (u.comp g.eval.toLinearMap)) z) := by
  apply G.regularBar.injective
  rw [regularAction_bar, regularBar_class, regularBar_class, G.cup_action_bar_test b,
    G.nerveCycle_bar b]

theorem regularAction_class (u : G.Dual) (z : G.FirstCocycles) :
    G.regularAction.rep.action u (G.firstClass z) = G.firstClass (G.nerveCycle u z) := by
  let := G.finite_dist
  let : Module.Finite K G.Aug :=
    Module.Finite.of_injective (show G.Aug →ₗ[K] G.Dist from
      ⟨⟨Subtype.val, fun _ _ => rfl⟩,fun _ _ => rfl⟩) Subtype.val_injective
  exact G.regularAction_class_test (Module.finBasis K G.Aug) G.generic u.lin z

/-- Hence the rational action is forced by the full regular complex
alone, independent of the chosen identification with normalized bars. -/
theorem regularAction_unique (X : G.AlgebraAction G.FirstRegularH)
    (h : ∀ (u : G.Dual) (z : G.FirstCocycles),
      X.rep.action u (G.firstClass z) = G.firstClass (G.nerveCycle u z)) :
    X = G.regularAction := by
  have e : X.ρ = G.regularAction.ρ := by
    apply AlgHom.ext
    intro x
    obtain ⟨z,rfl⟩ := G.firstClass_surjective x
    apply Bar.FiniteGroup.slice_ext_right
    intro u
    exact (h (Dual.ofLin G u) z).trans (G.regularAction_class _ z).symm
  generalize G.regularAction = Y at *
  cases X
  cases Y
  congr

theorem regularAction_grade (u : G.Dual) {x : G.FirstRegularH} {n : ℕ} (h : x ∈ G.firstDegree n) :
    G.regularAction.rep.action u x ∈ G.firstDegree n := by
  obtain ⟨z,hz,rfl⟩ := G.firstDegree_iff.mp h
  rw [regularAction_class]
  exact G.firstDegree_iff.mpr ⟨_,G.nerveRepresentation_grade u hz,rfl⟩

theorem regularAction_field (g : G.Point K) :
    G.regularAction.act g = (conjugate g).pullRegularH := by
  apply AlgHom.ext
  intro x
  apply G.regularBar.injective
  exact (AlgebraAction.Equivariant.on_act G.regularBar_equivariant g x).symm.trans
    ((DFunLike.congr_fun (G.cup_act g) _).trans ((conjugate g).regularBar_pull x).symm)


end
end CharTwo.AffineGroup
