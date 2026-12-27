import PhaseTwo.ManuscriptEarlyBarStep

/-! # A faithful restricted representation without assumptions on the center -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

omit [CharP K 2] in
theorem op_ext {f g : Ops K n} (h : ∀ l, f (atom K l) = g (atom K l)) : f = g := by
  apply (Finsupp.basisSingleOne (R := K) (ι := List (Fin n))).ext
  intro l
  rw [Finsupp.coe_basisSingleOne]
  exact h l

theorem left_bracket (x y : W) :
    left P e x * left P e y + left P e y * left P e x = left P e (P.bracket x y) := by
  apply op_ext
  intro l
  have h := swap_all P e (left P e) (atom K l)
    (fun i j h => (good P e l.length j).2 i h _ (atom_mem K le_rfl)) x y
  unfold Swap at h
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,h,
    add_comm (left P e y (left P e x _)) (left P e (P.bracket x y) _),add_assoc,CharTwo.twice K,add_zero]

theorem left_square (x : W) :
    left P e x * left P e x = left P e (P.rsq x) := by
  have hx : x ∈ Submodule.span K (Set.range e) := by rw [e.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact op_ext fun l => (good P e l.length i).1 _ (atom_mem K le_rfl)
  | zero => rw [P.rsq_zero,map_zero,zero_mul]
  | add a b _ _ ha hb =>
    rw [P.rsq_add,map_add,map_add,map_add,mul_add,add_mul,add_mul,← ha,← hb,← left_bracket]
    abel
  | smul c a _ ha =>
    rw [P.rsq_smul,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,ha,smul_smul,pow_two]

theorem left_injective : Function.Injective (left P e) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have h := left_repr P e x []
  rw [hx,LinearMap.zero_apply] at h
  apply e.repr.injective
  ext j
  rw [map_zero,Finsupp.zero_apply]
  have b := congrArg (fun w : Words K n => w [j]) h
  have hr (i : Fin n) : raw P e i [] = atom K [i] := by rw [raw.eq_def,ite_eq_left (by simp)]
  change (Finsupp.lapply [j] : Words K n →ₗ[K] K) (0 : Words K n) =
    (Finsupp.lapply [j] : Words K n →ₗ[K] K) (∑ i, e.repr x i • raw P e i []) at b
  rw [map_zero,map_sum] at b
  simpa only [hr,atom,Finsupp.zero_apply,Finsupp.lapply_apply,Finsupp.smul_apply,
    Finsupp.single_apply,List.cons.injEq,and_true,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using b.symm

end
end PhaseTwo.Manuscript.Bar
