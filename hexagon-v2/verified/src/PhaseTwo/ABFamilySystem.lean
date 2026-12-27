import PhaseTwo.ABFamilyRigidity

/-! # An equivariant system of approximate derivations -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- One step of the leading-component argument with a given lower bound
on the multiplication error. -/
theorem raise_step (red : G.Reductive) (D : G.FirstExt →ₗ[K] G.FirstExt)
    (he : ∀ (u : G.Dual) x,
      G.extAction.rep.action u (D x) = D (G.extAction.rep.action u x))
    (m : ℕ) (hm : 0 < m) (hd : Raises D m)
    (herr : ∀ p, ∀ x ∈ G.FirstExtq p, ∀ q, ∀ y ∈ G.FirstExtq q,
      D (x * y) - (D x * y + x * D y) ∈ extTail G (p + q + m + 1)) :
    Raises D (m+1) := by
  let T := component (firstExtNatGrading G) D m
  have ht : ∀ x, T x = 0 := by
    apply no_raising red m hm T (component_leibniz D _ herr)
      (component_equivariant red.smooth D he _)
    intro q x hx
    unfold T
    rw [component_on _ _ _ (proj_of_degree hx)]
    exact extInternal_proj_mem_FirstExtq _ _
  intro q x hx j hj
  by_cases heq : j = q + m
  · subst j
    have hz := ht x
    unfold T at hz
    rw [component_on _ _ _ (proj_of_degree hx)] at hz
    exact hz
  exact hd q x hx j (by omega)

/-- All coefficients of an algebra map can be treated simultaneously.
It suffices for the error bound of each coefficient at stage m to follow
from the lower order bounds for the entire family at stage m. -/
theorem simultaneous (red : G.Reductive) {I : Type} (D : I → G.FirstExt →ₗ[K] G.FirstExt)
    (he : ∀ i (u : G.Dual) x,
      G.extAction.rep.action u (D i x) = D i (G.extAction.rep.action u x))
    (h0 : ∀ i, Raises (D i) 1)
    (hstep : ∀ m, 0 < m → (∀ i, Raises (D i) m) →
      ∀ i p, ∀ x ∈ G.FirstExtq p, ∀ q, ∀ y ∈ G.FirstExtq q,
        D i (x*y) - (D i x * y + x * D i y) ∈ extTail G (p+q+m+1)) :
    ∀ i x, D i x = 0 := by
  have h (n : ℕ) : ∀ i, Raises (D i) (n+1) := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact fun i => raise_step red (D i) (he i) (n+1) (Nat.succ_pos n) (ih i)
        (hstep _ (Nat.succ_pos n) ih i)
  intro i x
  induction x using homogeneous_test with
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | hpure q x hx =>
    obtain ⟨T, ht⟩ := extInternal_decompose_nat (D i x)
    rw [← ht]
    exact Finset.sum_eq_zero fun j _ => h j i q x hx j (by omega)

end
end PhaseTwo.ABFamily
