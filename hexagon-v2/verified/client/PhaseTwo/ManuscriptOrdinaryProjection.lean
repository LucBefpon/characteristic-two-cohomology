import PhaseTwo.ManuscriptOrdinaryLattice
import PhaseTwo.RepDensity

/-!
# Detecting the ordinary highest lines by the zero eigenspace

The right toral operators need not preserve right invariance separately.
Their joint projection onto weight zero does. On a left highest line the
value of the projection at the identity is determined by the differential
of the left character.
-/

namespace PhaseTwo.ManuscriptOrdinary
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DefectGood
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a : A} {i : F.P}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem left_torus (h : d.weights.Highest G.regularL i a) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval a = (character (-i) t : K) * G.ε a := by
  have he := (d.weights.mem_eig _).mp h.1 (F.T.τ t⁻¹) ⟨_,rfl⟩
  change G.regularL _ _ = F.T.χ i _ • _ at he
  rw [F.T.χ_apply,character_inv] at he
  have hv := G.regular_left a (F.T.τ t⁻¹) 1
  rw [he,map_inv,inv_inv,mul_one,G.regular_one,map_smul,smul_eq_mul] at hv
  rw [character_neg]
  exact hv.symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem left_field (sep : G.separating) (h : d.weights.Highest G.regularL i a)
    {v : G.lie} (ht : v ∈ subgroupLie F.T.τ.range) :
    G.ε (Cartier.field G v a) = F.T.dChar (-i) v * G.ε a := by
  rw [Cartier.field_counit sep,F.T.tangent_restrict ht (b := G.ε a • F.T.charLift (-i)) ?_,
    map_smul,smul_eq_mul,mul_comm]
  · rfl
  intro t
  rw [left_torus h,map_smul,F.T.charLift_eval,smul_eq_mul,mul_comm]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem highest_proj (sep : G.separating) (h : d.weights.Highest G.regularL i a)
    (D : Diagonal (toralOp F n)) (k : toralFixed F n → K) :
    d.weights.Highest G.regularL i (D.proj k a) := by
  have he (g : G.Point K) := D.commute (G.regularL g) (fun j => Cartier.commute sep g j.val) k a
  refine ⟨(d.weights.mem_eig _).mpr fun t ht => ?_,fun g hg => ?_⟩
  · rw [he,(d.weights.mem_eig _).mp h.1 t ht,map_smul]
  rw [he,h.2 g hg]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem project_counit (sep : G.separating) (h : d.weights.Highest G.regularL i a)
    (D : Diagonal (toralOp F n)) (hz : ∀ j : toralFixed F n, F.T.dChar i j.val = 0) :
    G.ε (D.proj 0 a) = G.ε a := by
  have zero (k : toralFixed F n → K) (hk : k ≠ 0) : G.ε (D.proj k a) = 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
    have he := left_field sep (highest_proj sep h D k) j.property.1
    change G.ε (toralOp F n j (D.proj k a)) = _ at he
    rw [D.weight_proj k a j,map_smul,smul_eq_mul,F.T.dChar_neg j.property.1,hz,
      neg_zero,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hj
  have hc := congrArg G.ε (D.sum_proj a)
  rw [map_sum,Finset.sum_eq_single 0] at hc
  · exact hc
  · exact fun k _ hk => zero k hk
  intro h₀
  change G.ε (D.components a 0) = 0
  rw [D.zero_outside h₀,map_zero]

theorem open_counit (red : G.Reductive) (hi : n ^ 2 = 1) (ho : OpenAt F n)
    (hc : RightFixed n a) (h : d.weights.Highest G.regularL i a) (hne : a ≠ 0) :
    G.ε a ≠ 0 := by
  intro hz
  apply hne
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_zero]
  refine dense_of_open red ho a ?_ g
  intro k b hb he
  have hk : n * (b⁻¹ * k) * n = b⁻¹ * k := by
    apply (centralizer_iff (by rwa [← sq]) _).mp
    rw [mul_inv_rev]
    calc _ = b⁻¹ * (k * n * k⁻¹) * b := by group
         _ = n := by rw [← he]; group
  have hval := G.regular_right a (b⁻¹ * k) b
  rw [hc _ hk,mul_inv_cancel_left] at hval
  change G.regular a k = 0
  rw [← hval]
  have hb' := F.plus.inv_mem hb
  rw [(d.halves red).1] at hb'
  obtain ⟨t,ht,u,hu,hb''⟩ := F.T.half_mem.mp hb'
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  have hv := G.regular_left a b⁻¹ 1
  rw [inv_inv,mul_one,G.regular_one,← hb'',map_mul,mul_apply_eq_comp,h.2 u hu',
    (d.weights.mem_eig _).mp h.1 t ht,map_smul,hz,smul_zero] at hv
  exact hv.symm

end
end PhaseTwo.ManuscriptOrdinary
