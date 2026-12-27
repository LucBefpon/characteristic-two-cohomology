import CharTwo.VertexDualityWeights

/-!
# Direct-sum grading on a polynomial extension
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {W : IndexedAlgebra K R ℤ} (N : Internal W) (e : ι → ℕ)

def weightProj (q : ℤ) : MvPolynomial ι R →+ MvPolynomial ι R where
  toFun f := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset f.support (fun a => N.proj (q-wt e a) (f.coeff a))
      (fun a ha => mem_support_iff.mpr (fun h => ha (by rw [h,map_zero]))))
  map_zero' := by
    apply MvPolynomial.ext
    intro a
    exact map_zero (N.proj (q-wt e a))
  map_add' f g := by
    apply MvPolynomial.ext
    intro a
    exact map_add (N.proj (q-wt e a)) (f.coeff a) (g.coeff a)

theorem weightProj_apply (q : ℤ) (f : MvPolynomial ι R) (a : ι →₀ ℕ) :
    (weightProj N e q f).coeff a = N.proj (q-wt e a) (f.coeff a) := rfl

theorem weightProj_decompose (f : MvPolynomial ι R) :
    ∃ s : Finset ℤ, ∑ q ∈ s, weightProj N e q f = f := by
  classical
  let t (a : ι →₀ ℕ) := (N.indices (f.coeff a)).image (fun i : ℤ => i+wt e a)
  let s := f.support.biUnion t
  refine ⟨s,?_⟩
  apply MvPolynomial.ext
  intro a
  rw [MvPolynomial.coeff_sum]
  simp only [weightProj_apply]
  by_cases ha : a ∈ f.support
  · have hs : t a ⊆ s := Finset.subset_biUnion_of_mem t ha
    refine (Finset.sum_subset hs ?_).symm.trans ?_
    · intro i _ hi
      have hn : i-wt e a ∉ N.indices (f.coeff a) := fun hm => hi
        (Finset.mem_image.mpr ⟨_,hm,sub_add_cancel _ _⟩)
      exact congrArg Subtype.val (N.absent hn)
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    simp only [add_sub_cancel_right]
    exact (N.decompose (f.coeff a)).choose_spec
  have he : f.coeff a = 0 := by_contra fun h => ha (mem_support_iff.mpr h)
  simp only [he,map_zero,Finset.sum_const_zero]

def weightedInternal : Internal (weighted W e) where
  proj := weightProj N e
  homogeneous _ _ _ := N.homogeneous _ _
  on_pure := by
    intro q x hx p
    apply MvPolynomial.ext
    intro a
    rw [weightProj_apply,N.on_pure (hx a)]
    simp only [sub_left_inj]
    split <;> rfl
  decompose := weightProj_decompose N e
  multiply := (weighted W e).mul
  scalar c := weighted_C W e (N.scalar c)
  positive := by
    intro q x hq hx
    apply MvPolynomial.ext
    intro a
    exact N.positive (by omega) (hx a)

end
end CharTwo.Canonical.Ambient
