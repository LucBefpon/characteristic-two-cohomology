import PhaseTwo.HeightTowerStable
import PhaseTwo.HeightConjugateExtension

/-! # Height bounds over a larger algebraically closed field -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)

variable {E U : Type} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [CommRing U] [Algebra E U] {f : R →+* U} (k : Scalar.Extends K E f)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
variable {Z : (G.extendField E).AlgebraAction U}
  (hf : ∀ x, Z.ρ (f x) = k.coactionMap A (X.ρ x))

variable [CharP L 2] [IsAlgClosed L] [CharP E 2] [IsAlgClosed E]
  {F : (G.extendField L).Flag} (d : F.Data) {P : (G.extendField E).Flag} (u : P.Data)
  {m : ℤ}

open _root_.PhaseTwo.HeightConjugate
variable {g : (G.extendField E).Point E}
    (hg : ∀ t : Lˣ, g * elevate E (toral d t) * g⁻¹ = toral u (extendUnits E t))

omit [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsScalarTower K L E] [Algebra K E]
    [CharP E 2] [IsAlgClosed E] in
theorem units_pow (t : Lˣ) (n : ℤ) :
    (↑(extendUnits E t ^ n) : E) = algebraMap L E ↑(t^n) := by
  rw [extendUnits,← map_zpow]
  rfl

omit [CharP E 2] [IsScalarTower K L E] [Algebra K L] in
theorem bound_extension {x : U} {n : ℤ} (hn : n ≤ m)
    (hz : ∀ t : Lˣ, Z.rep.onPoints (toral u (extendUnits E t)) x =
      algebraMap L E (↑(t ^ n) : L) • x) :
    (u.split Z.rep).Bound m x := by
  intro a ha
  change m < u.height a at ha
  obtain ⟨t,_,ht⟩ := odd_powers (K := L) _ (sub_ne_zero.mpr (hn.trans_lt ha).ne)
  have hp := Flag.cocharacter_proj u (u.split Z.rep) u.twiceRho (extendUnits E t) a x
  change (u.split Z.rep).proj a (Z.rep.onPoints (toral u (extendUnits E t)) x) =
    (↑(extendUnits E t ^ u.height a) : E) • (u.split Z.rep).proj a x at hp
  rw [hz t,map_smul,units_pow] at hp
  by_contra hnx
  have ee : t^n = t^u.height a :=
    Units.ext ((algebraMap L E).injective (smul_left_injective E hnx hp))
  exact ht (by rw [zpow_sub,ee,mul_inv_cancel])

include he hf hg
omit [CharP E 2] in
theorem higher_weight {a : F.P} (ha : d.height a ≤ m) {x : S} (hx : x ∈ d.weight Y.rep a) :
    (u.split Z.rep).Bound m (Z.rep.onPoints g (intermediate h k x)) := by
  apply bound_extension u ha (L := L)
  intro t
  have hw : Y.rep.onPoints (toral d t) x = (↑(t^d.height a) : L) • x :=
    Flag.cocharacter_eig d hx d.twiceRho t
  rw [← hg,← mul_apply_eq_comp,← map_mul,mul_assoc,inv_mul_cancel,mul_one,map_mul,
    mul_apply_eq_comp,compare_elevate h k he hf,hw,ground_scale (intermediate_extends h k),
    map_smul]

omit [CharP E 2] in
theorem higher_vector {x : S} (hx : x ∈ d.W Y.rep m) :
    (u.split Z.rep).Bound m (Z.rep.onPoints g (intermediate h k x)) := by
  intro a ha
  let v := d.split Y.rep
  rw [← v.sum_proj x,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : d.height i ≤ m
  · exact higher_weight h k he hf d u hg hi (v.weight_proj i x) a ha
  rw [show v.proj i x = 0 from v.bound hx i (lt_of_not_ge hi),map_zero,map_zero,map_zero]

omit [CharP E 2] in
theorem higher_span {x : U} (hx : x ∈ extendSpace (intermediate_extends h k) (d.W Y.rep m)) :
    (u.split Z.rep).Bound m (Z.rep.onPoints g x) := by
  intro a ha
  obtain ⟨s,hs⟩ := (intermediate_extends h k).expand x
  rw [← hs,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,map_smul,higher_vector h k he hf d u hg
    ((mem_extendSpace _ _ _).mp hx _) a ha,smul_zero]

variable [Algebra.FiniteType K A]

omit [CharP E 2] in
theorem higher (red : G.Reductive) (m : ℤ) :
    extendSpace (intermediate_extends h k) (d.W Y.rep m) ≤ u.W Z.rep m := by
  intro x hx p
  have hs := tower_stable h k he hf (d.W Y.rep m) (fun v _ hv =>
    d.W_rational Y.rep ((G.extendField L).separating_of_smooth (red.extendField L).smooth) hv v)
    (g⁻¹ * p) hx
  have hh := higher_span h k he hf d u hg hs
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at hh

end
end PhaseTwo.HeightField
