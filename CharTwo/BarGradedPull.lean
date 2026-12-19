import CharTwo.BarGradedOrderSum

/-!
# Naturality of the order direct sum

The map on the direct sum acts coefficientwise by the actual quotient maps.
No reductivity or geometric point hypothesis is needed here.
-/

noncomputable section

open scoped DirectSum
open CharTwo.Symbol

namespace CharTwo.AffineGroup.Hom

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {J : AffineGroup K C} (f : G.Hom H)

theorem pull_orderAt {i : ℤ} {x : H.T} (hx : x ∈ H.orderAt i) :
    f.pullT x ∈ G.orderAt i := f.pullT_mem hx

def pullOrderSpace (i : ℤ) : H.orderSpace i →ₗ[K] G.orderSpace i :=
  (f.pullT.toLinearMap.domRestrict (H.orderSpace i)).codRestrict (G.orderSpace i)
    fun x => f.pull_orderAt x.property

def pullOrderQuotient (i : ℤ) : H.orderQuotient i →ₗ[K] G.orderQuotient i :=
  (H.higherOrder i).mapQ (G.higherOrder i) (f.pullOrderSpace i)
    (fun x hx => f.pull_orderAt (i := i+1) (x := x.val) hx)

theorem pullOrderQuotient_class (i : ℤ) (x : H.T) (hx : x ∈ H.orderAt i) :
    f.pullOrderQuotient i (H.orderClass i x hx) =
      G.orderClass i (f.pullT x) (f.pull_orderAt hx) := rfl

def pullOrderSum : H.OrderSum →ₐ[K] G.OrderSum :=
  G.orderSumEquiv.symm.toAlgHom.comp (f.pullGrT.comp H.orderSumEquiv.toAlgHom)

theorem orderSum_natural (z : H.OrderSum) :
    G.orderSumEquiv (f.pullOrderSum z) = f.pullGrT (H.orderSumEquiv z) :=
  G.orderSumEquiv.apply_symm_apply _

theorem pullOrderSum_term (i : ℤ) (x : H.T) (hx : x ∈ H.orderAt i) :
    f.pullOrderSum (H.orderTerm i x hx) = G.orderTerm i (f.pullT x) (f.pull_orderAt hx) := by
  by_cases hi : i < 0
  · rw [G.orderTerm_negative hi, H.orderTerm_negative hi, map_zero]
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, i = ↑q := ⟨i.toNat,by omega⟩
  apply G.orderSumEquiv.injective
  rw [f.orderSum_natural, H.orderSumEquiv_nat q x (H.orderSpace_mem.mp hx),
    f.pullGrT_term]
  exact (G.orderSumEquiv_nat q _ _).symm

theorem pullOrderSum_of (i : ℤ) (x : H.orderQuotient i) :
    f.pullOrderSum (DirectSum.of H.orderQuotient i x) =
      DirectSum.of G.orderQuotient i (f.pullOrderQuotient i x) := by
  obtain ⟨x,hx,rfl⟩ := H.orderClass_surjective i x
  exact f.pullOrderSum_term i x hx

theorem pullOrderSum_lmap :
    f.pullOrderSum.toLinearMap = DirectSum.lmap f.pullOrderQuotient := by
  apply LinearMap.ext
  intro z
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of i x =>
    rw [← DirectSum.lof_eq_of K, DirectSum.lmap_lof]
    exact f.pullOrderSum_of i x

theorem pullOrderSum_component (z : H.OrderSum) (i : ℤ) :
    (f.pullOrderSum z) i = f.pullOrderQuotient i (z i) := by
  change (f.pullOrderSum.toLinearMap z) i = _
  rw [f.pullOrderSum_lmap, DirectSum.lmap_apply]

theorem pullOrderSum_degree {i : ℤ} {z : H.OrderSum} (h : z ∈ H.orderSummand i) :
    f.pullOrderSum z ∈ G.orderSummand i := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,(f.pullOrderSum_of i x).symm⟩

theorem pullOrderSum_id : (id G).pullOrderSum = AlgHom.id K G.OrderSum := by
  apply AlgHom.ext
  intro z
  apply G.orderSumEquiv.injective
  rw [orderSum_natural, pullGrT_id]
  rfl

theorem pullOrderSum_comp (g : H.Hom J) :
    (g.comp f).pullOrderSum = f.pullOrderSum.comp g.pullOrderSum := by
  apply AlgHom.ext
  intro z
  apply G.orderSumEquiv.injective
  rw [AlgHom.comp_apply, orderSum_natural, orderSum_natural, orderSum_natural,
    pullGrT_comp, AlgHom.comp_apply]

end CharTwo.AffineGroup.Hom
