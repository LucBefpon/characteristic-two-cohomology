import CharTwo.LocalCoroot

/-!
# Restricted square of an integral cocharacter tangent

The tangent space to the torus is closed under convolution square.
On each Laurent character this squares its tangent value. Integer
pairings are fixed by Frobenius, including the pairing with the
opposite root. Hence the element supplied by the Gauss identity is toral.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    {G : AffineGroup K A} {r : ℕ} {x : G.lie}

namespace Torus
variable (T : G.Torus r)

theorem tangent_sq (hx : x ∈ subgroupLie T.τ.range) : G.rsq x ∈ subgroupLie T.τ.range := by
  intro z hz
  change (x.val * x.val).lin z = 0
  rw [G.dual_left]
  apply hx
  rintro _ ⟨t,rfl⟩
  change (G.pointDual (T.τ t)).lin _ = 0
  rw [← G.dual_left,G.dual_right]
  apply hx
  rintro _ ⟨u,rfl⟩
  change (G.pointDual (T.τ u)).lin _ = 0
  rw [← G.dual_right,← map_mul,← map_mul,G.pointDual_apply]
  exact hz _ ⟨_,rfl⟩

theorem dChar_sq (hx : x ∈ subgroupLie T.τ.range) (a : Lattice r) :
    T.dChar a (G.rsq x) = (T.dChar a x)^2 := by
  rw [pow_two]
  exact T.tangent_character hx a (T.charLift_eval a)

theorem toral (hx : x ∈ subgroupLie T.τ.range)
    (h : ∀ a, ∃ n : ℤ, T.dChar a x = (n:K)) : G.rsq x = x := by
  apply sub_eq_zero.mp
  apply T.dChar_detect ((subgroupLie _).sub_mem (T.tangent_sq hx) hx)
  intro a
  obtain ⟨n,hn⟩ := h a
  rw [map_sub,T.dChar_sq hx,hn,sub_eq_zero]
  exact map_intCast (frobenius K 2) n

end Torus

namespace Flag.Data.Root
variable [Infinite K] {F : G.Flag} {d : F.Data} {a : F.P} (r : d.Root a)

theorem coroot_square : G.rsq r.corootTangent = r.corootTangent :=
  F.T.toral r.coroot_mem fun b => ⟨_,r.coroot_pair b⟩

variable [Algebra.FiniteType K A]

theorem coroot_orthogonal {b : F.P} (hb : Lattice.pair b (d.coroot a) = 0)
    {v : G.lie} (hv : F.T.Weight b v) : G.model.ad r.corootTangent v = 0 := by
  rw [r.coroot_action hv,hb,Int.cast_zero,zero_smul]

theorem coroot_self (ha : a ∈ d.roots) : G.model.ad r.corootTangent r.minus.vector = 0 := by
  rw [r.coroot_action r.minus.vector_weight,neg_pair,(d.reflection _ ha).1,
    Int.cast_neg,Int.cast_ofNat,CharTwo.two_eq_zero,neg_zero,zero_smul]

end Flag.Data.Root
end
end CharTwo.AffineGroup
