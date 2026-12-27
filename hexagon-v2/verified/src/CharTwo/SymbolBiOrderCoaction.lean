import CharTwo.BarGradedAction
import CharTwo.IndexedLift

/-!
# The coefficientwise coaction on an algebra of constrained sums

The ambient rational algebra action must preserve each prescribed
coefficient subspace. Neither density of rational points nor finiteness
of the filtration is required. Multiplicativity is checked on tensors.
-/

noncomputable section
namespace CharTwo.IndexedAlgebra
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A B ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [AddCommMonoid ι] {G : AffineGroup K A} (E : IndexedAlgebra K B ι) (X : G.AlgebraAction B)

def ComponentStable : Prop :=
  ∀ i, ∀ x ∈ E.space i, ∀ u : G.Dual, X.rep.action u x ∈ E.space i

namespace ComponentStable
variable {E X} (h : E.ComponentStable X)

include h in
theorem rep_exists (i : ι) :
    ∃ V : G.Representation (E.space i), V.Intertwines X.rep (E.space i).subtype :=
  Representation.induce X.rep _ (E.space i).subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact h i x.val x.property u

def rep (i : ι) := (h.rep_exists i).choose

theorem rep_val (i : ι) (u : G.Dual) (x : E.space i) :
    ((h.rep i).action u x).val = X.rep.action u x.val :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp (h.rep_exists i).choose_spec u x).symm

def component (i : ι) : E.space i →ₗ[K] E.sums ⊗[K] A :=
  (TensorProduct.map (E.incl i) LinearMap.id).comp (h.rep i).coact

theorem slice (i : ι) (x : E.space i) (u : G.Dual) :
    Bar.FiniteGroup.slice u.lin (h.component i x) = E.incl i ((h.rep i).action u x) := by
  unfold component
  rw [LinearMap.comp_apply,Bar.FiniteGroup.slice_map]
  rfl

theorem component_extend (i : ι) (p : B →ₗ[K] E.sums)
    (hp : p.comp (E.space i).subtype = E.incl i) (x : E.space i) :
    h.component i x = TensorProduct.map p LinearMap.id (X.ρ x.val) := by
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Bar.FiniteGroup.slice u.lin _ = Bar.FiniteGroup.slice u.lin _
  rw [h.slice,Bar.FiniteGroup.slice_map]
  change _ = p (X.rep.action u x.val)
  rw [← h.rep_val i u x]
  exact (LinearMap.congr_fun hp _).symm

theorem component_one : h.component 0 ⟨1,E.one⟩ = 1 := by
  obtain ⟨p,hp⟩ := (E.incl 0).exists_extend
  rw [h.component_extend 0 p hp]
  have hh : p 1 = 1 := (LinearMap.congr_fun hp (⟨1,E.one⟩ : E.space 0)).trans E.incl_unit
  change TensorProduct.map p LinearMap.id (X.ρ 1) = _
  rw [map_one,Algebra.TensorProduct.one_def, TensorProduct.map_tmul,hh]
  rfl

private theorem tensor_product (i j : ι) (p : B →ₗ[K] E.sums)
    (hp : p.comp (E.space (i+j)).subtype = E.incl (i+j))
    (x : E.space i ⊗[K] A) (y : E.space j ⊗[K] A) :
    TensorProduct.map p LinearMap.id
      (TensorProduct.map (E.space i).subtype LinearMap.id x *
        TensorProduct.map (E.space j).subtype LinearMap.id y) =
    TensorProduct.map (E.incl i) LinearMap.id x * TensorProduct.map (E.incl j) LinearMap.id y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,add_mul,hx,hz]
  | tmul a r =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,mul_add,hy,hz]
    | tmul b s =>
      simp only [TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,LinearMap.id_apply,
        E.incl_mul]
      exact congrArg (· ⊗ₜ[K] (r*s)) (LinearMap.congr_fun hp
        (⟨a.val*b.val,E.mul a.property b.property⟩ : E.space (i+j)))

theorem component_mul (i j : ι) (x : E.space i) (y : E.space j) :
    h.component (i+j) ⟨x.val*y.val,E.mul x.property y.property⟩ =
      h.component i x * h.component j y := by
  obtain ⟨p,hp⟩ := (E.incl (i+j)).exists_extend
  rw [h.component_extend (i+j) p hp]
  have hm (k : ι) (z : E.space k) :
      X.ρ z.val = TensorProduct.map (E.space k).subtype LinearMap.id ((h.rep k).coact z) :=
    (h.rep_exists k).choose_spec z
  change TensorProduct.map p LinearMap.id (X.ρ (x.val*y.val)) = _
  rw [map_mul,hm i x,hm j y]
  exact tensor_product i j p hp _ _

def coaction : E.sums →ₐ[K] E.sums ⊗[K] A := E.lift (C := ↥E.sums ⊗[K] A) h.component h.component_one h.component_mul

theorem operator (u : G.Dual) (i : ι) (x : E.space i) :
    AlgebraAction.operator G h.coaction u (E.incl i x) = E.incl i ((h.rep i).action u x) := by
  change Bar.FiniteGroup.slice u.lin (E.lift (C := ↥E.sums ⊗[K] A) h.component h.component_one h.component_mul (E.incl i x)) = _
  erw [E.lift_incl,h.slice]

def action : G.AlgebraAction E.sums := by
  apply AlgebraAction.ofOperator G h.coaction
  · intro z
    induction z using E.induction with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add,ha,hb]
    | hom i x => rw [h.operator,map_one,one_apply_eq_self]
  · intro u v z
    induction z using E.induction with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add,ha,hb]
    | hom i x => rw [h.operator,h.operator,h.operator,map_mul]; rfl

theorem incl_action (u : G.Dual) (i : ι) (x : E.space i) :
    h.action.rep.action u (E.incl i x) = E.incl i ((h.rep i).action u x) :=
  h.operator u i x

theorem project_action (u : G.Dual) (i : ι) (x : E.sums) :
    E.component i (h.action.rep.action u x) = (h.rep i).action u (E.component i x) := by
  induction x using E.induction with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom j y =>
    rw [h.incl_action]
    by_cases hi : i = j
    · subst j
      rw [E.component_incl,E.component_incl]
    · rw [E.component_other hi,E.component_other hi,map_zero]

theorem action_coeff (u : G.Dual) (x : E.sums) (i : ι) :
    (h.action.rep.action u x).val.coeff i = X.rep.action u (x.val.coeff i) :=
  (congrArg Subtype.val (h.project_action u i x)).trans (h.rep_val i u (E.component i x))

include h in
theorem action_class (i : ι) (x : E.space i) (g : G.Point K) :
    (X.act g x.val) ∈ E.space i := by
  rw [← X.act_rep]
  exact h i _ x.property (G.pointDual g)

theorem act_coeff (g : G.Point K) (x : E.sums) (i : ι) :
    (h.action.act g x).val.coeff i = X.act g (x.val.coeff i) := by
  rw [← AlgebraAction.act_rep,← AlgebraAction.act_rep]
  exact h.action_coeff (G.pointDual g) _ i

theorem incl_test (i : ι) :
    Representation.TestMap (h.rep i) h.action.rep (E.incl i) :=
  (Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u x => h.incl_action u i x)

theorem coeff_test (i : ι) :
    Representation.TestMap h.action.rep (h.rep i) (E.component i) :=
  (Representation.intertwines_test _ _ _).mp
    ((Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u x => (h.project_action u i x).symm)

end ComponentStable
end CharTwo.IndexedAlgebra
