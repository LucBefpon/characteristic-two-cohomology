import CharTwo.LocalRootVelocity

/-!
# Coroot tangents and opposite brackets

Differentiate the exact Gauss identity along the cocharacter. Projecting
onto weight zero identifies the derivative with the commutator of the
specified opposite parameter vectors. In particular evaluation on every
character gives the actual integral root pairing, reduced in the field.
-/

namespace CharTwo.AffineGroup.Flag.Data.Root
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Symbol.RationalPath
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} (r : d.Root a)

theorem coroot_identity (z : Kˣ) :
    r.n * r.plus.u ((↑(z⁻¹) : K) + 1) * r.n⁻¹ *
      (r.plus.u 1 * r.minus.u ((z : K) + 1) * (r.plus.u 1)⁻¹) *
      r.plus.u ((↑(z⁻¹) : K) + 1) = F.T.τ (cocharacter (d.coroot a) z) := by
  have hp (x y : K) : r.plus.u (x+y) * r.plus.u y = r.plus.u x := by
    rw [← r.plus.add,add_assoc,twice K,add_zero]
  have hm : r.n⁻¹ * (r.plus.u 1 * r.minus.u ((z : K) + 1) * (r.plus.u 1)⁻¹) =
      r.plus.u 1 * r.minus.u (z : K) * r.plus.u 1 := by
    rw [r.inv,r.representative,r.plus.involution,← mul_assoc,← mul_assoc,
      mul_assoc (r.plus.u 1 * r.minus.u 1),← r.plus.add,twice K,r.plus.zero,mul_one,
      mul_assoc (r.plus.u 1),← r.minus.add,add_left_comm,twice K,add_zero]
  rw [mul_assoc _ r.n⁻¹,hm,← mul_assoc,← mul_assoc,mul_assoc r.n,hp,
    mul_assoc _ (r.plus.u 1),← r.plus.add,add_left_comm,twice K,add_zero,r.gauss]
  let t := (↑(z⁻¹) : K)
  have hn : r.n * r.n = 1 := by nth_rw 1 [← r.inv];exact inv_mul_cancel _
  rw [← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc r.n (r.plus.u t),← r.plus.add,twice K,r.plus.zero,mul_one,
    hn,one_mul,mul_assoc,← r.plus.add,twice K,r.plus.zero,mul_one]

variable [Infinite K]

def corootTangent : G.lie :=
  localAd r.n r.plus.vector + localAd (r.plus.u 1) r.minus.vector + r.plus.vector

theorem coroot_velocity :
    HasVelocity (fun t => F.T.τ (cocharacter (d.coroot a) (unitLine 1 t))) r.corootTangent := by
  have he := HasVelocity.comp r.plus unitLine_inverse_delta
  have hf := HasVelocity.comp r.minus unitLine_delta
  have h := ((he.conj r.n).mul (hf.conj (r.plus.u 1))).mul he
  simpa only [r.coroot_identity,corootTangent] using h

theorem coroot_mem : r.corootTangent ∈ subgroupLie F.T.τ.range := r.coroot_velocity.toral

theorem coroot_pair (b : F.P) : F.T.dChar b r.corootTangent = (Lattice.pair b (d.coroot a) : K) :=
  r.coroot_velocity.pairing b

theorem coroot_ne {b : F.P} (hb : (Lattice.pair b (d.coroot a) : K) ≠ 0) : r.corootTangent ≠ 0 := by
  intro he
  exact hb (by rw [← r.coroot_pair,he,map_zero])

variable [Algebra.FiniteType K A]

theorem coroot_action {b : F.P} {v : G.lie} (hv : F.T.Weight b v) :
    G.model.ad r.corootTangent v = (Lattice.pair b (d.coroot a) : K) • v := by
  rw [F.T.tangent_ad r.coroot_mem hv,r.coroot_pair]

theorem coroot_bracket (ha : a ∈ d.roots) :
    G.model.ad r.minus.vector r.plus.vector = r.corootTangent := by
  have hs := F.T.tangent_weight_zero r.coroot_mem
  have h₀ := ((d.positive _).mp ha).1
  have hn := r.implements.adjoint r.plus.vector_weight
  rw [d.reflection_neg _ ha] at hn
  have he := d.weightProj_same hs
  rw [corootTangent,map_add,map_add,d.weightProj_other (Ne.symm (neg_ne_zero.mpr h₀)) hn,
    d.weightProj_other (Ne.symm h₀) r.plus.vector_weight,zero_add,add_zero] at he
  obtain ⟨N,hN,hx⟩ := r.plus.expansion r.minus.vector
  rw [hx,map_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))] at he
  · rw [one_pow,one_smul,d.weightProj_same (Grade.toral_weight r r.minus.vector_weight),
      Parameter.term_one,← hx] at he
    exact he
  intro i _ hi
  have hw := r.plus.term_weight r.minus.vector_weight i
  rw [one_pow,one_smul,d.weightProj_other _ hw]
  intro hh
  have ht := congrArg (fun x => Lattice.pair x (d.coroot a)) hh
  rw [zero_pair,add_pair,neg_pair,smul_pair,(d.reflection _ ha).1] at ht
  omega

end
end CharTwo.AffineGroup.Flag.Data.Root
