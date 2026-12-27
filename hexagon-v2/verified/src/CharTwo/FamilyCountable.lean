import CharTwo.FamilyCoordinates

/-!
# A countable spanning sequence of a finite type algebra

The spanning sequence is the image of the monomials, without listing
ground-field elements. In particular there is no countability hypothesis
on the base field.
-/
namespace CharTwo.Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem of_spanning (v : ℕ → M) (hv : Submodule.span K (Set.range v) = ⊤) (x : M) :
    ∃ n, x ∈ initialSpan K v n := by
  have hx : x ∈ Submodule.span K (Set.range v) := hv.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨i+1,initial_mem v i⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨max i j,Submodule.add_mem _ (initial_mono v (le_max_left i j) hi)
      (initial_mono v (le_max_right i j) hj)⟩
  | smul c x _ h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Submodule.smul_mem _ c hi⟩

theorem polynomial_sequence {ι R : Type*} [Finite ι] [CommRing R] [Algebra K R]
    (p : MvPolynomial ι K →ₐ[K] R) (hp : Function.Surjective p) :
    ∃ v : ℕ → R, ∀ x, ∃ n, x ∈ initialSpan K v n := by
  classical
  have : Countable (ι →₀ ℕ) := Finsupp.equivFunOnFinite.injective.countable
  obtain ⟨d,hd⟩ := exists_surjective_nat (ι →₀ ℕ)
  let v := fun i => p (MvPolynomial.monomial (d i) 1)
  refine ⟨v,of_spanning v ?_⟩
  apply top_unique
  intro x htop
  clear htop
  obtain ⟨f,rfl⟩ := hp x
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | monomial u c =>
    obtain ⟨i,rfl⟩ := hd u
    have hm := Submodule.smul_mem (Submodule.span K (Set.range v)) c
      (Submodule.subset_span (Set.mem_range_self i))
    unfold v at hm
    rwa [← map_smul,MvPolynomial.smul_monomial,smul_eq_mul,mul_one] at hm

theorem finiteType_sequence (K R : Type*) [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R] :
    ∃ v : ℕ → R, ∀ x, ∃ n, x ∈ initialSpan K v n := by
  obtain ⟨_,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K R)
  exact polynomial_sequence p hp

end
end CharTwo.Family
