import PhaseTwo.LineRingSquare

/-!
# A finite square test valid after every base change

The bound is taken on the original family, before specializing it.
-/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] polynomial_reduced
variable (red : G.Reductive) (p : G.Cone →ₐ[K] R)

def scalars : Finset R := by
  classical
  exact (LineField.coordinates G).biUnion (fun b =>
    (Finset.range ((ray p (forward red b)).natDegree + 1)).image (coefficient red p b))

theorem coefficient_map (v : R →ₐ[K] S) (b : G.Involutions) (n : ℕ) :
    coefficient red (v.comp p) b n = v (coefficient red p b n) := by
  rw [coefficient,← ray_map]
  exact coeff_map v.toRingHom _

variable (v : R →ₐ[K] S) [IsReduced S]

theorem generators :
    (∃! q, Paired red (ray (v.comp p)) q) ↔
      ∀ b ∈ LineField.coordinates G, ∃ f : S[X], f^2 = ray (v.comp p) (forward red b) := by
  let u := ray (v.comp p)
  let f := u.toRingHom.comp (forward red)
  have hf (c : K) : f (algebraMap K G.Involutions c) = algebraMap K S[X] c ^ 2 := by
    change u (forward red _) = _
    rw [forward_scalar,map_pow,u.commutes]
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact (group_exists red u).trans
    (SquareField.on_generators f hf (SquareField.generated_top K G.Involutions))

theorem finite_criterion :
    (∃! q, Paired red (ray (v.comp p)) q) ↔
      ∀ a ∈ scalars red p, ∃ c : S, c^2 = v a := by
  classical
  constructor
  · intro h a ha
    obtain ⟨b,_,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp ha
    rw [← coefficient_map]
    exact (criterion red _).mp h b n
  intro h
  apply (generators red p v).mpr
  intro b hb
  apply square_of_even K _ (odd_vanishes red _ _)
  intro n
  change ∃ c : S, c^2 = coefficient red (v.comp p) b n
  rw [coefficient_map]
  by_cases hn : n < (ray p (forward red b)).natDegree + 1
  · apply h
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩⟩
  refine ⟨0,?_⟩
  rw [coefficient,coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_pow (by decide : 2 ≠ 0)]

end
end PhaseTwo.LineRing
