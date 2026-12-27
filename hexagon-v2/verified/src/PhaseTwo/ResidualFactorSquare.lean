import PhaseTwo.ResidualFactorDifference
import CharTwo.VertexRightFields
import CharTwo.Untwist

/-!
# Extracting a square root of a regular character

A regular character on a reductive group is a square if its restriction
to one maximal torus is a square. Root parameters are involutions on
geometric points. The torus calculation thus kills the remaining
directions of the right-invariant differential.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem character_square_at_flag (red : G.Reductive) (d : F.Data)
    (a : Aˣ) (ha : ∀ x y : G.Point K, (x*y).eval a.val = x.eval a.val * y.eval a.val)
    (b : A) (hb : ∀ t, (F.T.τ t).eval a.val = ((F.T.τ t).eval b)^2) :
    ∃ z : Aˣ, z.val^2 = a.val := by
  have sep := G.separating_of_smooth red.smooth
  have ht {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) : v.val.lin a.val = 0 := by
    have hz : v.val.lin (a.val - b^2) = 0 := by
      apply hv
      rintro _ ⟨t,rfl⟩
      rw [map_sub,map_pow,hb,sub_self]
    rwa [map_sub,sq,G.lie_derives v b b,CharTwo.add_self_eq_zero,sub_zero] at hz
  have hp {i : F.P} (q : F.Parameter i) : Cartier.field G q.vector a.val = 0 := by
    apply Cartier.kills_parameter sep
    intro t
    have hm : (q.u t).eval a.val * (q.u t).eval a.val = 1 := by
      rw [← ha,← q.add,CharTwo.add_self_eq_zero,q.zero]
      have hu : IsUnit ((1 : G.Point K).eval a.val) := a.isUnit.map _
      exact hu.mul_left_cancel (by rw [← ha,one_mul,mul_one])
    have he : (q.u t).eval a.val = 1 := by
      apply (frobenius_inj K 2)
      change (q.u t).eval a.val ^ 2 = (1 : K)^2
      rw [sq,hm,one_pow]
    apply sep
    intro x
    rw [← G.regular_apply,G.regular_right,G.regular_apply,ha,he,mul_one]
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let := red.domain
  let q := rank.rootGroups hr
  have hroot : q.RootSpaces := rank.spaces hr
  have hk (v : G.lie) : Cartier.field G v a.val = 0 := by
    let Z := ((Cartier.field G).flip a.val).ker
    change v ∈ Z
    rw [← weight_sum rank v]
    apply Z.add_mem
    · apply sep
      intro x
      change x.eval (Cartier.field G (d.weightProj 0 v) a.val) = x.eval 0
      have hl : G.regularL x⁻¹ a.val = x.eval a.val • a.val := by
        apply sep
        intro y
        rw [← G.regular_apply,G.regular_left,inv_inv,G.regular_apply,ha,map_smul,smul_eq_mul]
      rw [← G.regular_apply,Cartier.value sep,hl,map_smul,ht (rank.central _
        (d.weightProj_weight _ _)),smul_zero,map_zero]
    apply Z.sum_mem
    intro i hi
    rcases (d.mem_signedRoots _).mp hi with h|h
    · obtain ⟨k,hk⟩ := hroot.plus _ h _ (d.weightProj_weight i v)
      rw [hk]
      exact Z.smul_mem k (hp _)
    obtain ⟨k,hk⟩ := hroot.minus _ h (d.weightProj i v) (by
      rw [neg_neg]
      exact d.weightProj_weight i v)
    rw [hk]
    exact Z.smul_mem k (hp _)
  obtain ⟨z,hz⟩ := (mem_squares_iff (K := K) _).mp (Cartier.smooth_square sep red.smooth hk)
  have hu : IsUnit z := isUnit_of_mul_isUnit_left (show IsUnit (z*z) by rw [← sq,hz]; exact a.isUnit)
  exact ⟨hu.unit,hz⟩

theorem character_square (red : G.Reductive) {T : G.Torus r} (hT : T.Maximal)
    (a : Aˣ) (ha : ∀ x y : G.Point K, (x*y).eval a.val = x.eval a.val * y.eval a.val)
    (b : A) (hb : ∀ t, (T.τ t).eval a.val = ((T.τ t).eval b)^2) :
    ∃ z : Aˣ, z.val^2 = a.val := by
  obtain ⟨P,N,hP,hN,hPN⟩ := T.opposite_pair (T.structureCriteria red hT) red
  let D : G.Flag := ⟨r,T,hT,P,N,hP,hN,hPN⟩
  obtain ⟨q⟩ := D.data_exists red
  exact character_square_at_flag red q a ha b hb

end
end PhaseTwo.Residual

