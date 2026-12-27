import PhaseTwo.DefectGoodOperators
import CharTwo.VertexRightFields
import Extension.FixedVector

/-!
# Toral infinitesimal right translations and paired roots

We apply the simultaneous spectral projection to the part of Lie T fixed
by the chosen representative n. Every pair z + Ad(n)z for a root vector z
has a single infinitesimal weight, including when the two ordinary weights
are distinct.
-/

namespace PhaseTwo.DefectGood

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : G.Point K} {x : A} {v : G.lie} {γ : F.P}

abbrev toralFixed (F : G.Flag) (n : G.Point K) :=
  { v : G.lie // v ∈ subgroupLie F.T.τ.range ∧ localAd n v = v }

def toralOp (F : G.Flag) (n : G.Point K) (i : toralFixed F n) : Module.End K A :=
  Cartier.field G i.val

def toralWeight (n : G.Point K) (γ : F.P) (i : toralFixed F n) : K :=
  F.T.dChar γ i.val

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem toralDiagonal (sep : G.separating) (d : F.Data) (n : G.Point K) :
    Diagonal (toralOp F n) := by
  classical
  have S := d.split G.rightRegular.rep
  rw [G.rightRegular_points] at S
  intro x
  let s := S.support x
  let χ : F.P → toralFixed F n → K := toralWeight n
  let f (a : toralFixed F n → K) := ∑ μ ∈ s.filter (fun μ => χ μ = a), S.proj μ x
  refine ⟨s.image χ,f,?_,?_,?_⟩
  · intro a i
    unfold f
    rw [map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hw : Cartier.Eigen F μ (S.proj μ x) := by
      intro t
      have he := (d.weights.mem_eig _).mp (S.weight_proj μ x) (F.T.τ t) ⟨t,rfl⟩
      change G.regularR _ _ = F.T.χ μ (F.T.τ t) • _ at he
      rw [F.T.χ_apply] at he
      exact he
    rw [← (Finset.mem_filter.mp hμ).2]
    exact Cartier.Eigen.tangent sep hw i.property.1
  · intro a ha
    refine Finset.sum_eq_zero fun μ hμ => ?_
    obtain ⟨hμ,he⟩ := Finset.mem_filter.mp hμ
    exact (ha (Finset.mem_image.mpr ⟨μ,hμ,he⟩)).elim
  · exact (Finset.sum_fiberwise_of_maps_to (g := χ)
      (fun μ hμ => Finset.mem_image_of_mem χ hμ) (fun μ => S.proj μ x)).trans (S.sum_proj x)

omit [Infinite K] in
theorem pair_shift (n : G.Point K) (hv : F.T.Weight γ v) (a : toralFixed F n → K)
    (x : A) (hx : Eigen (toralOp F n) a x) :
    Eigen (toralOp F n) (a + toralWeight n γ)
      (Cartier.field G (v + localAd n v) x) := by
  intro i
  let w := v + localAd n v
  have had : G.model.ad i.val w = toralWeight n γ i • w := by
    have he := CharTwo.Extension.FixedVector.localAd_ad n i.val v
    rw [i.property.2,F.T.tangent_ad i.property.1 hv,map_smul] at he
    unfold w
    rw [map_add,← he,F.T.tangent_ad i.property.1 hv,smul_add]
    rfl
  have he := Cartier.bracket i.val w x
  have hix : Cartier.field G i.val x = a i • x := hx i
  rw [had,map_smul,LinearMap.smul_apply,hix,map_smul] at he
  change Cartier.field G i.val (Cartier.field G w x) =
    (a i + toralWeight n γ i) • Cartier.field G w x
  rw [add_smul,he,add_left_comm,← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem field_kill_velocity (sep : G.separating) {g : K → G.Point K}
    (hg : HasVelocity g v) (hx : ∀ t, G.regularR (g t) x = x) : Cartier.field G v x = 0 := by
  apply sep
  intro z
  rw [← G.regular_apply,Cartier.value sep,map_zero]
  have he := hg (G.regularL z⁻¹ x)
  unfold Symbol.RationalPath.First at he
  apply he.vanish
  intro t
  apply sub_eq_zero.mpr
  change (g t).eval (G.regularL z⁻¹ x) = _
  rw [← G.regular_apply,G.regular_left,inv_inv,← G.regular_right,hx]
  change G.regular x z = (1 : G.Point K).eval (G.regularL z⁻¹ x)
  rw [← G.regular_apply,G.regular_left,inv_inv,mul_one]

omit [Algebra.FiniteType K A] in
theorem parameter_velocity (q : F.Parameter γ) : HasVelocity q.u q.vector := by
  simpa only [one_mul,one_smul] using HasVelocity.parameter q 1

end
end PhaseTwo.DefectGood
