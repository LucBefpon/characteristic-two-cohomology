import CharTwo.VertexDualityTopForm

/-!
# The internal shift of top forms

An ordinary Kähler differential preserves internal degree when dX_i
is assigned the weight of X_i. On taking the top exterior power the
coefficient polynomial therefore has degree lower by the total weight.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι]
    {d : ℕ} {e : ι → ℕ} {j : ℤ}

def FormDegree (d : ℕ) (e : ι → ℕ) (j : ℤ) (v : Forms K σ ι) : Prop :=
  ∀ i, (dBasis K σ ι).repr v i ∈ (polynomials K σ d e).space (j - weights σ d e i)

omit [Fintype σ] [Fintype ι] in
theorem coordD_homogeneous {p : PolyRing K σ ι} (hp : p ∈ (polynomials K σ d e).space j)
    (i : ι ⊕ σ) : coordD i p ∈ (polynomials K σ d e).space (j - weights σ d e i) := by
  classical
  obtain ⟨q,rfl⟩ := (flatten K σ ι).surjective p
  rw [coordD_apply,AlgEquiv.symm_apply_apply,flatten_graded]
  rw [flatten_graded] at hp
  intro a ha
  rw [MvPolynomial.coeff_pderiv] at ha
  have hv := hp (a+Finsupp.single i 1) (left_ne_zero_of_mul ha)
  rw [map_add,wt_single,mul_one,Nat.cast_add] at hv
  omega

theorem exteriorD_homogeneous {p : PolyRing K σ ι} (hp : p ∈ (polynomials K σ d e).space j) :
    FormDegree d e j (exteriorD K σ ι p) := by
  intro i
  rw [exteriorD_apply,Module.Basis.repr_sum_self]
  exact coordD_homogeneous hp i

variable [DecidableEq σ] [DecidableEq ι]

theorem wedge_homogeneous {m : ι ⊕ σ → ℤ} {v : ι ⊕ σ → Forms K σ ι}
    (hv : ∀ i, FormDegree d e (m i) (v i)) :
    wedge K σ ι v ∈ (polynomials K σ d e).space ((∑ i, m i) - total σ d e) := by
  rw [wedge,Module.Basis.det_apply,Matrix.det_apply]
  apply Submodule.sum_mem
  intro π _
  have he : (∑ i, (m i - (weights σ d e (π i) : ℤ))) =
      (∑ i, m i) - total σ d e := by
    rw [Finset.sum_sub_distrib,←Nat.cast_sum,Equiv.sum_comp π,weights_sum]
  rw [←he]
  have hp := (polyInternal K σ d e).prod Finset.univ
    (q := fun i => m i - (weights σ d e (π i) : ℤ))
    (u := fun i => (dBasis K σ ι).repr (v i) (π i)) (fun i => hv i (π i))
  exact Submodule.smul_of_tower_mem _ (Equiv.Perm.sign π : ℤ) hp

theorem wedge_degree (d : ℕ) (e : ι → ℕ) :
    wedge K σ ι (fun i => exteriorD K σ ι (vars K σ ι i)) = 1 ∧
    (∀ i, FormDegree d e (weights σ d e i) (exteriorD K σ ι (vars K σ ι i))) ∧
    ∑ i, weights σ d e i = total σ d e :=
  ⟨wedge_basis,fun i => exteriorD_homogeneous (vars_mem i),weights_sum⟩

end
end CharTwo.Canonical.Ambient
