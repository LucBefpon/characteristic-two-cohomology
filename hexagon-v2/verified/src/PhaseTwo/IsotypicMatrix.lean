import PhaseTwo.IsotypicEntries

/-! # The endomorphism corner has dimension the square of the multiplicity -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] {n : I → ℕ}
namespace Rows
variable (r : Rows W I U n)
variable [Fintype I] (i : I)

def elementary (k l : Fin (n i)) : r.columns.corner i :=
  ⟨(r.put i k).comp (r.read i l),r.matrix_rational i k l,by
    apply LinearMap.ext
    intro y
    change r.put i k (r.read i l (r.row i y)) = _
    rw [r.read_row]
    rfl⟩

theorem matrix_elementary (x : U i) (u : U i →ₗ[E] E) (hu : u x = 1)
    (k l a b : Fin (n i)) :
    r.matrix i x u (r.elementary i k l) a b = if a = k then (if b = l then 1 else 0) else 0 := by
  change u (r.read i a (r.put i k (r.read i l (r.put i b x)))) = _
  by_cases ha : a = k
  · subst a
    rw [r.read_put,ite_eq_left rfl]
    by_cases hb : b = l
    · subst b
      rw [r.read_put,hu,ite_eq_left rfl]
    rw [r.read_ne (Ne.symm hb),map_zero,ite_eq_right hb]
  rw [r.read_ne ha,map_zero,ite_eq_right ha]

theorem matrix_surjective (x : U i) (u : U i →ₗ[E] E) (hu : u x = 1) :
    Function.Surjective (r.matrix i x u) := by
  intro f
  refine ⟨∑ k, ∑ l, f k l • r.elementary i k l,?_⟩
  funext a b
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,r.matrix_elementary i x u hu]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _),ite_eq_left rfl,ite_eq_left rfl,
    smul_eq_mul,mul_one]
  · intro l _ hl
    rw [ite_eq_left rfl,ite_eq_right hl.symm,smul_zero]
  intro k _ hk
  exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hk.symm,smul_zero]

theorem corner_equiv :
    Nonempty (r.columns.corner i ≃ₗ[E] (Fin (n i) → Fin (n i) → E)) := by
  have := r.nontrivial i
  obtain ⟨x,hx⟩ := exists_ne (0 : U i)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one E hx
  exact ⟨LinearEquiv.ofBijective _ ⟨r.matrix_injective i x u hu,r.matrix_surjective i x u hu⟩⟩

theorem corner_finrank : Module.finrank E (r.columns.corner i) = n i ^ 2 := by
  obtain ⟨e⟩ := r.corner_equiv i
  rw [e.finrank_eq,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul,pow_two]

end Rows
end
end PhaseTwo.Isotypic
