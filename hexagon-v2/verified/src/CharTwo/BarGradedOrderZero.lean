import CharTwo.BarGradedOrderSum
import CharTwo.TateSeparation

/-! # The order-zero summand is the ground field by evaluation at the identity -/

noncomputable section

namespace CharTwo.AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem order_zero_mem (x : G.T) : x ∈ G.orderAt 0 := by
  rw [G.orderAt_nonpos le_rfl]
  exact Submodule.mem_top

variable [CharP K 2]

theorem order_one_mem (x : G.T) : x ∈ G.orderAt (0+1) ↔ G.tateCounit x = 0 := by
  change x ∈ G.F 1 ↔ _
  rw [G.F_one, RingHom.mem_ker]

def orderZeroMap : G.orderQuotient 0 →ₗ[K] K :=
  (G.higherOrder 0).liftQ (G.tateCounit.toLinearMap.domRestrict (G.orderSpace 0))
    (fun x hx => (G.order_one_mem x.val).mp hx)

theorem orderZeroMap_class (x : G.T) (hx : x ∈ G.orderAt 0) :
    G.orderZeroMap (G.orderClass 0 x hx) = G.tateCounit x := rfl

theorem orderZeroMap_bijective : Function.Bijective G.orderZeroMap := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective 0 z
    exact (G.orderClass_zero_iff 0 x hx).mpr ((G.order_one_mem x).mpr hz)
  · intro c
    exact ⟨G.orderClass 0 (algebraMap K G.T c) (G.order_zero_mem _),G.tateCounit.commutes c⟩

def orderZeroEquiv : G.orderQuotient 0 ≃ₗ[K] K :=
  LinearEquiv.ofBijective G.orderZeroMap G.orderZeroMap_bijective

theorem orderZeroEquiv_class (x : G.T) (hx : x ∈ G.orderAt 0) :
    G.orderZeroEquiv (G.orderClass 0 x hx) = G.tateCounit x := rfl

theorem orderTerm_zero_formula (x : G.T) (hx : x ∈ G.orderAt 0) :
    G.orderTerm 0 x hx = algebraMap K G.OrderSum (G.tateCounit x) := by
  have he : G.orderClass 0 x hx = G.tateCounit x • G.orderClass 0 1 G.orderUnit_mem := by
    apply G.orderZeroEquiv.injective
    rw [G.orderZeroEquiv_class, map_smul, G.orderZeroEquiv_class, map_one, smul_eq_mul, mul_one]
  rw [Algebra.algebraMap_eq_smul_one, ← G.orderTerm_one]
  exact (congrArg (DirectSum.lof K ℤ G.orderQuotient 0) he).trans (map_smul _ _ _)

theorem orderSummand_zero :
    G.orderSummand 0 = LinearMap.range (Algebra.linearMap K G.OrderSum) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective 0 x
    exact ⟨_,(G.orderTerm_zero_formula x hx).symm⟩
  · rintro ⟨c,rfl⟩
    change algebraMap K G.OrderSum c ∈ _
    rw [Algebra.algebraMap_eq_smul_one, ← G.orderTerm_one]
    exact (G.orderSummand 0).smul_mem c (G.orderTerm_mem _ _ _)

end CharTwo.AffineGroup
