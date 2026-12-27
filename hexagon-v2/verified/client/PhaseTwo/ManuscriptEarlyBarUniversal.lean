import PhaseTwo.ManuscriptEarlyBarAlgebra

/-! # The universal property of the restricted enveloping algebra -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar
variable {R : Type} [Ring R] [Algebra K R] (f : W →ₗ[K] R)

def extend : U P e →ₗ[K] R :=
  (basis P e).constr K (ordered (fun i => f (e i)))

theorem extend_word (a : Index n) : extend P e f (uWord P e a) = ordered (fun i => f (e i)) a := by
  rw [← basis_apply,extend,Module.Basis.constr_basis]

theorem extend_gen (x : W) : extend P e f (gen P e x) = f x := by
  have h : (extend P e f).comp (gen P e) = f := by
    apply e.ext
    intro i
    exact extend_word P e f (some (Block.single i))
  exact DFunLike.congr_fun h x

def pair : W →ₗ[K] (U P e × R) := (gen P e).prod f

theorem pair_word (a : Index n) :
    ordered (fun i => pair P e f (e i)) a = (uWord P e a,extend P e f (uWord P e a)) := by
  rw [extend_word]
  exact ordered_pair (K := K) (fun i => gen P e (e i)) (fun i => f (e i)) a

theorem graph_mem (a : U P e) :
    (a,extend P e f a) ∈ orderedSpan K (fun i => pair P e f (e i)) := by
  let g := (LinearMap.id (R := K) (M := U P e)).prod (extend P e f)
  suffices h : Submodule.span K (Set.range (uWord P e)) ≤
      (orderedSpan K (fun i => pair P e f (e i))).comap g from
    h (uWord_span P e (Submodule.mem_top (x := a)))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,rfl⟩
  exact Submodule.subset_span ⟨b,pair_word P e f b⟩

theorem graph_eq {c : U P e × R} (hc : c ∈ orderedSpan K (fun i => pair P e f (e i))) :
    extend P e f c.1 = c.2 := by
  induction hc using Submodule.span_induction with
  | mem c hc => obtain ⟨a,rfl⟩ := hc; rw [pair_word]
  | zero => exact map_zero _
  | add a b _ _ ha hb => exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)
  | smul c a _ ha => exact (map_smul _ _ _).trans (congrArg (c • ·) ha)

variable (sq : ∀ x, f x * f x = f (P.rsq x))

include sq in
theorem extend_mul (a b : U P e) : extend P e f (a * b) = extend P e f a * extend P e f b := by
  have rel := relations P e (pair P e f) (fun x => Prod.ext (gen_square P e x) (sq x))
  have hh := span_mul (R := U P e × R) (fun i => pair P e f (e i)) rel
    (a := (a,extend P e f a)) (b := (b,extend P e f b))
    (graph_mem P e f a) (graph_mem P e f b)
  have hc := graph_eq P e f
    (c := (a,extend P e f a) * (b,extend P e f b)) hh
  exact hc

def universal (sq : ∀ x, f x * f x = f (P.rsq x)) : U P e →ₐ[K] R where
  toFun := extend P e f
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := extend_mul P e f sq
  map_one' := extend_word P e f none
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    exact (map_smul (extend P e f) _ 1).trans (congrArg (c • ·) (extend_word P e f none))

theorem alg_ext {g h : U P e →ₐ[K] R} (he : ∀ x, g (gen P e x) = h (gen P e x)) : g = h := by
  suffices H : g.toLinearMap = h.toLinearMap from AlgHom.ext fun x => DFunLike.congr_fun H x
  apply (basis P e).ext
  intro a
  rw [basis_apply,uWord]
  change g _ = h _
  rw [ordered_map,ordered_map]
  exact congrArg (fun v : Fin n → R => ordered v a) (funext fun i => he (e i))

include sq in
theorem universal_property : ∃! g : U P e →ₐ[K] R, ∀ x, g (gen P e x) = f x :=
  ⟨universal P e f sq,extend_gen P e f,fun _ hg =>
    alg_ext P e fun x => (hg x).trans (extend_gen P e f x).symm⟩

end
end PhaseTwo.Manuscript.Bar
