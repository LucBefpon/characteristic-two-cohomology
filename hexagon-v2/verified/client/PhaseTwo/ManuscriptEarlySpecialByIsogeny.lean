import PhaseTwo.ManuscriptEarlySpecialByKernel
import PhaseTwo.ManuscriptLateSpRecognition

/-! # Faithful flatness of the scalar quotient -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

theorem surjective : Function.Surjective ((projection K h).point (R := K)) := by
  let := finite K h
  let : Algebra.IsIntegral (fixed K n p) (Coord K n) := Algebra.IsIntegral.of_finite _ _
  let π := projection K h
  intro y
  let M : Ideal (fixed K n p) := RingHom.ker y.eval
  have hm : M.IsMaximal := RingHom.ker_isMaximal_of_surjective y.eval.toRingHom
    (fun k => ⟨algebraMap K _ k,y.eval.commutes k⟩)
  have hb : Ideal.under (fixed K n p) (⊥ : Ideal (Coord K n)) ≤ M := by
    intro x hx
    rw [show x = 0 from Subtype.ext hx]
    exact M.zero_mem
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M (⊥ : Ideal (Coord K n)) hb
  let : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under
    (R := fixed K n p) Q (hq.symm ▸ hm)
  obtain ⟨f,hf⟩ := Vertex.maximal_character K Q
  refine ⟨⟨f⟩,Point.ext (AlgHom.ext fun b => ?_)⟩
  have he : b - algebraMap K (fixed K n p) (y.eval b) ∈ M := by
    change y.eval (b - algebraMap K _ (y.eval b)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [← hq] at he
  have ht : π.pull (b - algebraMap K _ (y.eval b)) ∈ Q := he
  rw [← hf] at ht
  change f (π.pull (b - algebraMap K _ (y.eval b))) = 0 at ht
  rw [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply,
    sub_eq_zero] at ht
  exact ht

theorem quotient : ScalarQuotient (projection K h) p := by
  let := finite_type K h
  let := (reductive K n).domain
  refine ⟨h,⟨finite K h,?_,?_⟩,fun _ _ _ => kernel K h⟩
  · exact ManuscriptLate.Sp.surjective_flat
      (quotientGroup K h).separating_of_reduced (surjective K h)
  intro D _ _ g hg
  obtain ⟨u,hu,rfl⟩ := (kernel K h g).mp hg
  exact Subgroup.mem_center_iff.mpr fun z => (scale_central K u (powered h hu) z).symm

end ByScalars

end
end PhaseTwo.Manuscript.Special
