import CharTwo.SymbolSLNormalForm
import CharTwo.SymbolSLTest

/-!
# The inversion Tate algebra of SL₂ as a filtered polynomial algebra
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open MvPolynomial Symbol Local Local.Pairs
variable (K : Type) [Field K] [CharP K 2]

theorem same_class {p : P K} {z : Fixed K}
    (he : cls (group K).σ.toRingHom z = tateMap K p) :
    evaluate K (family K) z.val = double (Fin 2) K p := by
  rw [tateMap_apply,cls_eq_iff] at he
  obtain ⟨u,hu⟩ := he
  change u + (group K).σ u = z.val - bc K p at hu
  rw [← family_eval,← sub_eq_zero,← map_sub,← hu,map_add,family_fixed,twice K]

theorem tateMap_injective : Function.Injective (tateMap K) := by
  intro p q he
  exact double_injective ((family_eval K p).symm.trans (same_class K (z := fixedPoly K p) he))

/-- Polynomial presentation over the given field, including imperfect fields. -/
def tate : P K ≃ₐ[K] (group K).T :=
  AlgEquiv.ofBijective (tateMap K) ⟨tateMap_injective K,tateMap_surjective K⟩

theorem tate_apply (p : P K) :
    tate K p = cls (group K).σ.toRingHom (fixedPoly K p) := rfl

theorem tate_order (n : ℕ) (p : P K) :
    tate K p ∈ (group K).F n ↔ p ∈ O K ^ n := by
  constructor
  · intro hp
    obtain ⟨z,hz,he⟩ := mem_F.mp hp
    apply double_reflect K
    rw [← same_class K (z := z) he]
    exact family_order K hz
  intro hp
  exact ⟨fixedPoly K p,bc_order K hp,rfl⟩

theorem tate_components (n : ℕ) (p : P K) :
    tate K p ∈ (group K).F n ↔ ∀ i < n, homogeneousComponent i p = 0 :=
  (tate_order K n p).trans mem_origin_pow_iff

theorem tate_exact {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) (hne : p ≠ 0) :
    tate K p ∈ (group K).F n ∧ tate K p ∉ (group K).F (n+1) :=
  ⟨(tate_order K _ _).mpr (homogeneous_origin hp),
    fun h => hne (high_homogeneous hp ((tate_order K _ _).mp h))⟩

theorem tate_raises {n : ℕ} {p : P K} (hp : p ∈ O K ^ n) :
    tate K p ∈ (group K).F n := (tate_order K n p).mpr hp

end
end CharTwo.SL2
