import CharTwo.FamilyPolynomial
import CharTwo.FamilyFreePID
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Freeness of the extended Rees module over k[t]

The polynomial coordinates embed the Rees module into a direct sum
of copies of k[t]. The arbitrary-rank submodule theorem then gives
freeness. The ring of coefficients may have zero divisors.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {W : ℕ → Ideal R} [Filtration W]

namespace Coordinates
variable (c : Coordinates fun n => (W n).restrictScalars K)


theorem finite_project (a : Rees K W) : ∃ n : ℕ, ∀ i, n ≤ i → c.project i a = 0 := by
  induction a using Family.induction K W with
  | zero => exact ⟨0,fun _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨max m n,fun i hi => ?_⟩
    rw [map_add,hm i ((le_max_left _ _).trans hi),hn i ((le_max_right _ _).trans hi),zero_add]
  | term j x hx =>
    obtain ⟨n,hn⟩ := c.finite x
    exact ⟨n,fun i hi => by rw [project_mon,hn i hi,map_zero]⟩

theorem project_support (a : Rees K W) : (Function.support (fun i => c.project i a)).Finite := by
  obtain ⟨n,hn⟩ := c.finite_project a
  exact (Set.finite_Iio n).subset (fun i hi => lt_of_not_ge (fun h => hi (hn i h)))

def embedding : Rees K W →ₗ[Polynomial K] ℕ →₀ Polynomial K where
  toFun a := Finsupp.ofSupportFinite _ (c.project_support a)
  map_add' a b := by
    ext i : 1
    simp only [Finsupp.add_apply,Finsupp.ofSupportFinite_coe,map_add]
  map_smul' p a := by
    ext i : 1
    simp only [Finsupp.smul_apply,Finsupp.ofSupportFinite_coe,RingHom.id_apply,smul_eq_mul]
    exact c.project_smul i p a

theorem embedding_apply (a : Rees K W) (i : ℕ) : (c.embedding a) i = c.project i a :=
  congrFun Finsupp.ofSupportFinite_coe i

theorem embedding_injective : Function.Injective c.embedding := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext j
  change a.val.coeff j = 0
  apply c.separates
  intro i
  by_cases h : j + c.q i < 0
  · exact c.vanishes_early i h _ (a.prop j)
  have he := c.project_coeff i a (j+c.q i).toNat
  rw [← embedding_apply,ha,Finsupp.zero_apply,Polynomial.coeff_zero,
    show (((j+c.q i).toNat : ℤ)-c.q i) = j by omega] at he
  exact he.symm

end Coordinates

theorem free_rees (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (W : ℕ → Ideal R) [Filtration W] (sep : ∀ x, (∀ i, x ∈ W i) → x = 0) :
    Module.Free (Polynomial K) (Rees K W) := by
  obtain ⟨v,hv⟩ := finiteType_sequence K R
  obtain ⟨c⟩ := coordinates v (fun i => (W i).restrictScalars K)
    (fun _ _ h => Filtration.down (W := W) h) sep hv
  exact free_of_embedding c.embedding c.embedding_injective

end
end CharTwo.Family

#print axioms CharTwo.Family.free_rees
