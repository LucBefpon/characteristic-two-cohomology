import CharTwo.SymbolCoefficientTest

/-!
# Independence and dimension of the coefficient space

Distinct simple modules over a split group contribute independent
squares of their dimensions to its ring of regular functions.
-/
namespace CharTwo.Symbol.SimpleFamily
noncomputable section
set_option autoImplicit false

variable {K Γ Λ I : Type} [Field K] [Group Γ] {W : Weights K Γ Λ} [Fintype I]
  {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module.Finite K (V i)] (F : SimpleFamily W V)

theorem isolated (x : Source K V) (hx : x ∈ F.relations) (i : I)
    (ho : ∀ k, k ≠ i → ∀ j, x k j = 0)
    (ht : ∀ j, ∃ c : K, x i j = c • F.top i) : ∀ j, x i j = 0 := by
  classical
  choose c hc using ht
  let b := Module.finBasis K (V i)
  let f := ∑ j, c j • b.coord j
  have hf : ∀ g, f (F.act i g (F.top i)) = 0 := by
    intro g
    have h : F.test x g = 0 := hx g
    unfold test at h
    rw [Finset.sum_eq_single i] at h
    · simp only [hc,map_smul] at h
      rw [show f = _ from rfl,LinearMap.sum_apply]
      exact h
    · exact fun k _ hki => Finset.sum_eq_zero fun j _ => by rw [ho k hki j,map_zero,map_zero]
    · simp
  intro j
  have hz := F.orbit_test i (F.top i) (F.nonzero i) f hf (b j)
  unfold f at hz
  rw [LinearMap.sum_apply,Finset.sum_eq_single j] at hz
  · simp only [LinearMap.smul_apply,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
      ite_true,smul_eq_mul,mul_one] at hz
    rw [hc,hz,zero_smul]
  · intro k _ hk
    rw [LinearMap.smul_apply,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
      ite_eq_right (Ne.symm hk),smul_zero]
  · simp

theorem zero_of_test (x : Source K V) (hx : ∀ g, F.test x g = 0) : x = 0 := by
  classical
  let S := Finset.univ.filter fun i => ∃ j, x i j ≠ 0
  by_contra hn
  have hs : S.Nonempty := by
    by_contra he
    apply hn
    funext i j
    by_contra h
    exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,h⟩⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i => W.ht (F.label i)) hs
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨g,hg⟩ := F.translate_top i (x i k) hk
  let v := F.decomposition.proj (F.label i) (F.action g x)
  have hv : v ∈ F.relations := F.decomposition.proj_mem
    (fun t _ => F.stable t) (F.stable g x hx) _
  have hvj : ∀ a j, v a j =
      (F.split a).proj (F.label i) (F.act a g (x a j)) :=
    fun a j => F.decomposition_apply _ _ a j
  have hp : ∀ a j, v a j ≠ 0 → F.label i = F.label a ∧ ∃ c : K, v a j = c • F.top a := by
    intro a j h
    have hn' : x a j ≠ 0 := fun e => h (by rw [hvj,e,map_zero,map_zero])
    have ha := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hn'⟩)
    have hw : v a j ∈ W.eig (F.act a) (F.label i) := by
      rw [hvj]
      exact (F.split a).weight_proj _ _
    exact (F.peak a _ _ hw h).resolve_left (not_lt.mpr ha)
  have hother : ∀ a, a ≠ i → ∀ j, v a j = 0 := by
    intro a ha j
    by_contra h
    exact ha (F.distinct (hp a j h).1.symm)
  have htop : ∀ j, ∃ c : K, v i j = c • F.top i := by
    intro j
    by_cases h : v i j = 0
    · exact ⟨0,by rw [h,zero_smul]⟩
    · exact (hp i j h).2
  exact hg ((hvj i k).symm.trans (F.isolated v hv i hother htop k))

def matrix : Source K V →ₗ[K] Γ → K where
  toFun x := F.test x
  map_add' x y := by
    funext g
    simp only [test,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext g
    simp only [test,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem matrix_injective : Function.Injective F.matrix :=
  (injective_iff_map_eq_zero _).mpr fun x hx => F.zero_of_test x (fun g => congrFun hx g)

theorem source_rank : Module.finrank K (Source K V) =
    ∑ i, Module.finrank K (V i) * Module.finrank K (V i) := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Col,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

end
end CharTwo.Symbol.SimpleFamily
