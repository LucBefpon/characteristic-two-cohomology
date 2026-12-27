import PhaseTwo.ManuscriptEarlyBarSpan

/-! # Mapping ordered monomials and their spans -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar

def letters : Index n → List (Fin n)
  | none => []
  | some b => b.letters

theorem letters_inj : Function.Injective (letters (n := n)) := by
  intro a b h
  cases a <;> cases b
  · exact rfl
  · exact absurd h.symm (Block.ne_nil _)
  · exact absurd h (Block.ne_nil _)
  · exact congrArg some (Block.ext h)

theorem letters_sorted (a : Index n) : (letters a).Pairwise (· < ·) := by
  cases a with
  | none => exact List.Pairwise.nil
  | some b => exact b.sorted

variable {R S : Type} [Ring R] [Ring S] (v : Fin n → R)

theorem mulList_eq_prod (l : List (Fin n)) (h : l ≠ []) :
    mulList v l = (l.map v).prod := by
  induction l with
  | nil => contradiction
  | cons i t ih =>
    by_cases ht : t = []
    · subst t; simp only [mulList_single,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    · rw [mulList_cons _ _ _ ht,ih ht,List.map_cons,List.prod_cons]

theorem ordered_prod (a : Index n) : ordered v a = ((letters a).map v).prod := by
  cases a with
  | none => rfl
  | some b => exact mulList_eq_prod _ _ b.ne_nil

variable [Algebra K R] [Algebra K S]

omit [CharP K 2] in
theorem ordered_map (g : R →ₐ[K] S) (a : Index n) :
    g (ordered v a) = ordered (fun i => g (v i)) a := by
  rw [ordered_prod,ordered_prod,map_list_prod,List.map_map]; rfl

omit [CharP K 2] in
theorem points_mem (f : W →ₗ[K] R) (x : W) : f x ∈ orderedSpan K (fun i => f (e i)) := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span K (Set.range (fun i => f (e i))) ≤
    orderedSpan K (fun i => f (e i))) (span_points e f x)
  rintro _ ⟨i,rfl⟩
  exact ordered_mem _ (some (Block.single i))

omit [CharP K 2] in
include K in
theorem ordered_pair (w : Fin n → S) (a : Index n) :
    ordered (fun i => (v i,w i)) a = (ordered v a,ordered w a) :=
  Prod.ext (ordered_map _ (AlgHom.fst K R S) a) (ordered_map _ (AlgHom.snd K R S) a)

end
end PhaseTwo.Manuscript.Bar
