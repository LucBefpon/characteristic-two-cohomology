import CharTwo.VertexDirectGrading

/-!
# Finite-dimensional modules supported at a power of the irrelevant ideal

Only the piece in degree zero is required to be finite dimensional.
No generation-in-degree-one hypothesis is used.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
set_option autoImplicit false
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M]
    [Module K M] [Module R M] [IsScalarTower K R M] {U : IndexedAlgebra K R ℤ}
    (L : Internal U)

theorem reduced_coefficient (a : R) : a - L.proj 0 a ∈ irrelevant U := by
  obtain ⟨S,hS⟩ := L.decompose a
  rw [←hS,map_sum,←Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [L.on_pure (L.homogeneous j a)]
  by_cases hj : 0 = j
  · rw [ite_eq_left hj,sub_self]; exact Submodule.zero_mem _
  rw [ite_eq_right hj,sub_zero]
  by_cases h : 0 < j
  · exact Ideal.subset_span ⟨j,h,L.homogeneous j a⟩
  rw [L.positive (by omega : j < 0) (L.homogeneous j a)]
  exact Submodule.zero_mem _

abbrev lower (U : IndexedAlgebra K R ℤ) (M : Type) [AddCommGroup M] [Module R M] :=
  irrelevant U • (⊤ : Submodule R M)

include L in
theorem finite_step [Module.Finite K (U.space 0)] [Module.Finite R M]
    [Module.Finite K (lower U M)] : Module.Finite K M := by
  obtain ⟨d,x,hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let f : ((Fin d → U.space 0) × ↥(lower U M)) →ₗ[K] M := {
    toFun q := (∑ i, (q.1 i).val • x i) + q.2.val
    map_add' q p := by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,add_smul,
        Finset.sum_add_distrib]
      abel
    map_smul' c q := by
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul_of_tower,
        RingHom.id_apply,smul_assoc,Finset.smul_sum,smul_add] }
  apply Module.Finite.of_surjective f
  intro y
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show y ∈ Submodule.span R (Set.range x) by rw [hx]; trivial)
  have ht : y - (∑ i, L.proj 0 (a i) • x i) ∈ lower U M := by
    rw [←ha,←Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [←sub_smul]
    exact Submodule.smul_mem_smul (reduced_coefficient L (a i)) Submodule.mem_top
  exact ⟨(fun i => L.projection 0 (a i),⟨_,ht⟩),add_sub_cancel _ _⟩

omit [Module K M] [IsScalarTower K R M] in
theorem lower_killed {m : ℕ} (h : ∀ a ∈ (irrelevant U)^(m+1), ∀ y : M, a • y = 0) :
    ∀ a ∈ (irrelevant U)^m, ∀ y : lower U M, a • y = 0 := by
  intro a ha y
  apply Subtype.ext
  change a • y.val = (0 : M)
  refine Submodule.smul_induction_on y.property (fun b hb x _ => ?_) (fun x z hx hz => ?_)
  · rw [←mul_smul]
    exact h _ (by rw [pow_succ];exact Ideal.mul_mem_mul ha hb) _
  rw [smul_add,hx,hz,add_zero]

theorem finite_length [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    (L : Internal U) (m : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    [Module.Finite R M], (∀ a ∈ (irrelevant U)^m, ∀ y : M, a • y = 0) → Module.Finite K M := by
  induction m with
  | zero =>
    intro M _ _ _ _ _ h
    have e (y : M) : y = 0 := by
      simpa only [one_smul] using h 1 (by rw [pow_zero,Ideal.one_eq_top];trivial) y
    let : Subsingleton M := ⟨fun x y => (e x).trans (e y).symm⟩
    infer_instance
  | succ m ih =>
    intro M _ _ _ _ _ h
    let : Module.Finite R (lower U M) := Module.Finite.of_fg (IsNoetherian.noetherian _)
    let : Module.Finite K (lower U M) := ih (lower_killed h)
    exact finite_step L

end
end CharTwo.Canonical.Stage
