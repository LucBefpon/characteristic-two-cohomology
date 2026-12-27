import CharTwo.BarGradedExt
import CharTwo.BarGradedCoordinates

/-!
# Fixed representatives for the order direct sum

Equality of two representatives can use a transfer. The product of two
symbols is calculated on their original fixed representatives, with no
choice of representatives of maximal order.
-/

noncomputable section

open Frontier.Tate CharTwo.Symbol

namespace CharTwo.AffineGroup

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (G : AffineGroup K A) {p q : ℕ}

def orderRepresentative (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) : G.OrderSum :=
  G.orderTerm q (Symbol.cls G.σ.toRingHom a) (G.orderSpace_mem.mpr (cls_mem_F ha))

theorem orderRepresentative_mem (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.orderRepresentative a ha ∈ G.orderSummand q := G.orderTerm_mem _ _ _

theorem orderRepresentative_onto {z : G.OrderSum} (hz : z ∈ G.orderSummand q) :
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
      G.orderRepresentative a ha = z := by
  obtain ⟨x,rfl⟩ := hz
  obtain ⟨x,hx,rfl⟩ := G.orderClass_surjective q x
  obtain ⟨a,ha,rfl⟩ := mem_F.mp (G.orderSpace_mem.mp hx)
  exact ⟨a,ha,rfl⟩

theorem orderRepresentative_mul (a b : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ p) (hb : b.val ∈ G.m ^ q) :
    G.orderRepresentative a ha * G.orderRepresentative b hb =
      G.orderRepresentative (a*b) (mul_pow_mem ha hb) := by
  refine (G.orderTerm_mul (i := p) (j := q)
    (G.orderSpace_mem.mpr (cls_mem_F ha)) (G.orderSpace_mem.mpr (cls_mem_F hb))).trans ?_
  exact G.orderTerm_congr ((map_mul (Symbol.cls G.σ.toRingHom) a b).symm)

theorem orderRepresentative_zero_iff (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    G.orderRepresentative a ha = 0 ↔
      ∃ b : A, a.val + (b + G.σ b) ∈ G.m ^ (q+1) := by
  unfold orderRepresentative
  erw [G.orderTerm_zero_iff]
  change Symbol.cls G.σ.toRingHom a ∈ G.F (q+1) ↔ _
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨b,hb⟩ := (Symbol.cls_eq_iff z a).mp he
    refine ⟨b,?_⟩
    change b + G.σ b = z.val - a.val at hb
    rwa [hb,add_sub_cancel]
  · rintro ⟨b,hb⟩
    let z : fixedRing G.σ.toRingHom := ⟨a.val + (b + G.σ b),by
      change G.σ (a.val + (b + G.σ b)) = _
      rw [map_add,map_add,G.involutive b,show G.σ a.val = a.val from a.property,
        add_comm (G.σ b),RingHom.id_apply]⟩
    exact ⟨z,hb,(Symbol.cls_eq_iff z a).mpr ⟨b,(add_sub_cancel_left a.val (b + G.σ b)).symm⟩⟩

theorem orderRepresentative_eq_iff (a b : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) (hb : b.val ∈ G.m ^ q) :
    G.orderRepresentative a ha = G.orderRepresentative b hb ↔
      ∃ c : A, a.val - b.val + (c + G.σ c) ∈ G.m ^ (q+1) := by
  have hk : (a-b).val ∈ G.m ^ q := (G.m ^ q).sub_mem ha hb
  rw [← sub_eq_zero,← show G.orderRepresentative (a-b) hk =
      G.orderRepresentative a ha - G.orderRepresentative b hb from ?_,
    G.orderRepresentative_zero_iff]
  · rfl
  change G.orderRepresentative (a-b) hk =
    DirectSum.of G.orderQuotient q (G.orderClass _ _ (G.orderSpace_mem.mpr (cls_mem_F ha))) -
      DirectSum.of G.orderQuotient q (G.orderClass _ _ (G.orderSpace_mem.mpr (cls_mem_F hb)))
  rw [← map_sub]
  apply congrArg (DirectSum.of G.orderQuotient (q : ℤ))
  exact congrArg (G.higherOrder q).mkQ (Subtype.ext (map_sub (Symbol.cls G.σ.toRingHom) a b))

variable {G} {J : AffineGroup K B}

theorem Hom.pullOrderSum_representative (f : G.Hom J) (a : fixedRing J.σ.toRingHom)
    (ha : a.val ∈ J.m ^ q) :
    f.pullOrderSum (J.orderRepresentative a ha) =
      G.orderRepresentative (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha) :=
  f.pullOrderSum_term q _ _

namespace Reductive

variable [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

theorem orderSumSymbol_initial (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    h.orderSumSymbol (G.orderRepresentative a ha) = G.barExt (G.initialClass h.smooth a ha) := by
  unfold orderRepresentative
  rw [h.orderSumSymbol_apply,G.orderSumEquiv_nat q _ (cls_mem_F ha),
    h.extSymbol_apply,h.symbols.formula]

theorem orderSumSymbol_product (a b : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ p) (hb : b.val ∈ G.m ^ q) :
    h.orderSumSymbol (G.orderRepresentative a ha) * h.orderSumSymbol (G.orderRepresentative b hb) =
      G.barExt (G.initialClass h.smooth (a*b) (mul_pow_mem ha hb)) := by
  rw [← map_mul,G.orderRepresentative_mul,h.orderSumSymbol_initial]

end Reductive
end CharTwo.AffineGroup
