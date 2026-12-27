import PhaseTwo.ResidualProductDegreeSingle

/-!
# Mixed squaring in any finite set of variables
-/
namespace PhaseTwo.Residual.OpenProduct
noncomputable section
open CharTwo MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K ι : Type} [Field K] {C D : Type} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D]

open _root_.PhaseTwo.Chart
variable [DecidableEq ι]

def selective (e : D →ₐ[K] C) (t : Finset ι) : MvPolynomial ι D →ₐ[K] MvPolynomial ι C :=
  variablePower e fun i => if i ∈ t then 2 else 1

theorem selective_C (e : D →ₐ[K] C) (t : Finset ι) (y : D) :
    selective e t (MvPolynomial.C y) = MvPolynomial.C (e y) := poly_C _ _ _

theorem selective_X (e : D →ₐ[K] C) (t : Finset ι) (i : ι) :
    selective e t (X i) = (X i)^(if i ∈ t then 2 else 1 : ℕ) := poly_X _ _ _

theorem selective_empty (e : D →ₐ[K] C) (u : MvPolynomial ι D) :
    selective e ∅ u = MvPolynomial.map e.toRingHom u := by
  induction u using MvPolynomial.induction_on with
  | C x => rw [selective_C,map_C]; rfl
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | mul_X u i hu => rw [map_mul,map_mul,hu,selective_X,ite_eq_right (Finset.notMem_empty _),pow_one,map_X]

theorem selective_insert (e : D →ₐ[K] C) {t : Finset ι} {i : ι} (h : i ∉ t) :
    selective e (insert i t) = (squareAt K C i).comp (selective e t) := by
  apply poly_ext
  · intro y
    rw [AlgHom.comp_apply,selective_C,selective_C,squareAt_C]
  intro j
  rw [AlgHom.comp_apply,selective_X,selective_X,map_pow]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left (Finset.mem_insert_self _ _),ite_eq_right h,pow_one,squareAt_X]
  rw [squareAt_other K C i j he]
  simp only [Finset.mem_insert,Ne.symm he,false_or]

variable [CharP K 2] [IsDomain C] {e : D →ₐ[K] C}

theorem selective_inj (he : Function.Injective e) (t : Finset ι) :
    Function.Injective (selective e t) := by
  apply variablePower_inj he (m := fun i => if i ∈ t then 1 else 2)
  intro i
  split <;> rfl

theorem selective_degree [IsDomain D] (he : Function.Injective e) (t : Finset ι) :
    Degree.degree (selective e t).toRingHom (selective_inj he t) =
      2^t.card * Degree.degree e.toRingHom he := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    exact (Degree.degree_congr _ _ (MvPolynomial.map_injective e.toRingHom he)
      (selective_empty e)).trans (degree_map ι _ he)
  | @insert i t h ht =>
    have hc := Degree.degree_comp (selective e t).toRingHom (selective_inj he t)
      (squareAt K C i).toRingHom (squareAt_inj K C i)
    have heq := Degree.degree_congr (selective e (insert i t)).toRingHom
      (selective_inj he _) (j := (squareAt K C i).toRingHom.comp (selective e t).toRingHom)
      ((squareAt_inj K C i).comp (selective_inj he t))
      (fun u => DFunLike.congr_fun (selective_insert e h) u)
    refine heq.trans (hc.symm.trans ?_)
    rw [ht,squareAt_two,Finset.card_insert_of_notMem h,pow_succ]
    ac_rfl

end
end PhaseTwo.Residual.OpenProduct

