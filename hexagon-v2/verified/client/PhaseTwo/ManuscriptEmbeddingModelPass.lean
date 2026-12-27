import PhaseTwo.ManuscriptEmbeddingModelScale
import PhaseTwo.ManuscriptEmbeddingModelConductor

/-!
# Passing the conductor from a cone to its affine chart
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

open Polynomial
variable [IsDomain S] {h : R →ₐ[K] Polynomial S}

omit [IsDomain S] in
theorem Standard.lift (s : Standard h) {a b : S} (e : Equation a b) :
    ∃ (k : ℕ) (u v : R), h u = Polynomial.C a * Polynomial.X ^ (k+k) ∧
      h v = Polynomial.C b * Polynomial.X ^ k ∧ Equation u v := by
  obtain ⟨n,c,he⟩ := e
  obtain ⟨k,u,v,d,hu,hv,hd⟩ := uniform s a b c n
  refine ⟨k,u,v,hu,hv,n,d,s.injective ?_⟩
  rw [map_pow,hu,map_sum,scale he]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul,map_mul,map_pow,map_pow,hu,hv,hd _ hi]

theorem Standard.coeff (s : Standard h) {x : R} (hx : x ∈ conductor R)
    (i : ℕ) : (h x).coeff i ∈ conductor S := by
  intro a b hb e
  obtain ⟨k,u,v,hu,hv,he⟩ := s.lift e
  have hn : v ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hv
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hb) (pow_ne_zero k Polynomial.X_ne_zero) hv.symm
  obtain ⟨r,hr⟩ := hx u v hn he
  have ht := congrArg h hr
  rw [map_mul,map_mul,hu,hv,pow_add] at ht
  have hh : (h x * Polynomial.C a) * Polynomial.X ^ k = Polynomial.C b * h r := by
    apply (mul_left_inj' (pow_ne_zero k Polynomial.X_ne_zero)).mp
    convert ht using 1 <;> ring
  refine ⟨(h r).coeff (i+k),?_⟩
  simpa only [Polynomial.coeff_mul_X_pow,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul]
    using congrArg (fun z : Polynomial S => z.coeff (i+k)) hh

end
end PhaseTwo.ManuscriptEmbedding.Model
