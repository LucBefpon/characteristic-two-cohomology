import CharTwo.SymbolFlag
import CharTwo.Conjugation

/-!
# Finiteness of the action of the torus normalizer

The pullbacks of any chosen torus character by normalizer representatives
belong to a single finite family of characters. This follows by expanding
the universal conjugation coaction in the torus coordinate after lifting
the character to the group coordinate algebra. It proves finiteness of the
normalizer action without using classification or a faithful matrix group.
-/
namespace CharTwo
open Symbol CharTwo.Lattice Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace Lattice
variable {r : ℕ} {K : Type} [Field K]

def unitVector (i : Fin r) : Lattice r := Pi.single i 1

theorem sum_unit (x : Lattice r) : (∑ i, x i • unitVector i) = x := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [Pi.smul_apply,unitVector,Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro j _ hji
    rw [Pi.smul_apply,unitVector,Pi.single_eq_of_ne (Ne.symm hji),smul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

theorem character_smul (z : ℤ) (a : Lattice r) (t : TorusPoints K r) :
    character (z • a) t = (character a t)^z := by
  simp only [character,Pi.smul_apply,smul_eq_mul,mul_comm z,zpow_mul,Finset.prod_zpow]

theorem present [Infinite K] {i : Lattice r} {S : Finset (Lattice r)} {c : Lattice r → K}
    (h : ∀ u : TorusPoints K r, ∑ j ∈ S, (character j u : K) • c j = (character i u : K)) :
    i ∈ S := by
  classical
  by_contra hi
  let e (j : Lattice r) := if j = i then (-1 : K) else c j
  have hz : ∀ u : TorusPoints K r, ∑ j ∈ insert i S, (character j u : K) • e j = 0 := by
    intro u
    rw [Finset.sum_insert hi,show e i = -1 from ite_eq_left rfl,smul_eq_mul,mul_neg,mul_one]
    have he : ∑ j ∈ S, (character j u : K) • e j = (character i u : K) := by
      rw [← h]
      exact Finset.sum_congr rfl fun j hj => congrArg ((character j u : K) • ·)
        (ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj)))
    rw [he,neg_add_cancel]
  have hf := coefficient_zero _ e hz i (Finset.mem_insert_self _ _)
  rw [show e i = -1 from ite_eq_left rfl,neg_eq_zero] at hf
  exact one_ne_zero hf

end Lattice

namespace AffineGroup.Flag
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} (F : G.Flag)

/-- Integral endomorphisms realized on characters by the torus normalizer. -/
def normalizerMaps : Submonoid (Module.End ℤ F.P) where
  carrier := {w | ∃ n : G.Point K, ∀ t, ∃ u, n⁻¹*F.T.τ t*n = F.T.τ u ∧
    ∀ a, character (w a) t = character a u}
  one_mem' := ⟨1,fun t => ⟨t,by rw [inv_one,one_mul,mul_one],fun _ => rfl⟩⟩
  mul_mem' := by
    rintro w v ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨g*h,fun t => ?_⟩
    obtain ⟨u,hu,he⟩ := hg t
    obtain ⟨s,hs,hf⟩ := hh u
    refine ⟨s,?_,fun a => (he (v a)).trans (hf a)⟩
    rw [← hs,← hu,mul_inv_rev]
    simp only [mul_assoc]

variable [Infinite K]

theorem normalizer_support (i : F.P) :
    ∃ s : Finset F.P, ∀ w ∈ F.normalizerMaps, w i ∈ s := by
  obtain ⟨a,ha⟩ := F.T.character_regular i
  obtain ⟨S,v,hv⟩ := F.T.expand (TensorProduct.comm K A A (G.conjugationMap a))
  refine ⟨S,?_⟩
  rintro w ⟨g,hg⟩
  apply Lattice.present (K := K) (c := fun j => g.eval (v j))
  intro t
  obtain ⟨u,hu,he⟩ := hg t
  have eq := congrArg g.eval (hv S (Finset.Subset.refl _) t)
  simp only [map_sum,map_smul] at eq
  rw [eq,he,← ha,← hu,← G.conjugation_eval (F.T.τ t).eval g]
  change _ = productMap (F.T.τ t).eval g.eval (G.conjugationMap a)
  generalize G.conjugationMap a = b
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.comm_tmul,Bar.FiniteGroup.slice_simple,map_smul,productMap_apply_tmul]
    rfl

theorem normalizer_finite : Finite F.normalizerMaps := by
  choose s hs using F.normalizer_support
  let code (w : F.normalizerMaps) (j : Fin F.rank) : s (unitVector j) :=
    ⟨w.val (unitVector j),hs _ _ w.property⟩
  apply Finite.of_injective code
  intro w v he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [← sum_unit x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,show w.val (unitVector j) = v.val (unitVector j) from
      congrArg Subtype.val (congrFun he j)]

end AffineGroup.Flag
end
end CharTwo
