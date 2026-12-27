import PhaseTwo.HeightHigher

/-! # Recovering height bounds by extracting coefficients over the smaller field -/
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

omit [CharP L 2] [IsAlgClosed L] [CharP E 2] [IsAlgClosed E] in
theorem intermediate_part_smul (b : E →ₗ[L] L) (c : L) (z : U) :
    (intermediate_extends h k).part b (algebraMap L E c • z) =
      c • (intermediate_extends h k).part b z := by
  obtain ⟨y,rfl⟩ := (compare h k).surjective z
  rw [← map_smul,intermediate_coeff,intermediate_coeff,IsScalarTower.algebraMap_smul E,map_smul]

include he hf hg
omit [CharP E 2] in
theorem lower_weight (b : E →ₗ[L] L) {a : P.P} (ha : u.height a ≤ m)
    {x : U} (hx : x ∈ u.weight Z.rep a) :
    (d.split Y.rep).Bound m ((intermediate_extends h k).part b (Z.rep.onPoints g⁻¹ x)) := by
  apply bound_of_torsion d Y.rep ha
  intro t _
  have hw : Z.rep.onPoints (toral u (extendUnits E t)) x =
      (↑(extendUnits E t ^ u.height a) : E) • x :=
    Flag.cocharacter_eig u hx u.twiceRho (extendUnits E t)
  have eq : elevate E (toral d t) * g⁻¹ = g⁻¹ * toral u (extendUnits E t) := by
    rw [← hg,mul_assoc,inv_mul_cancel_left]
  rw [← compare_slice h k he hf,← mul_apply_eq_comp,← map_mul,eq,map_mul,mul_apply_eq_comp,
    hw,units_pow,map_smul,intermediate_part_smul]

omit [CharP E 2] in
theorem lower_vector (b : E →ₗ[L] L) {x : U} (hx : x ∈ u.W Z.rep m) :
    (d.split Y.rep).Bound m ((intermediate_extends h k).part b (Z.rep.onPoints g⁻¹ x)) := by
  intro a ha
  let r := u.split Z.rep
  rw [← r.sum_proj x,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : u.height i ≤ m
  · exact lower_weight h k he hf d u hg b hi (r.weight_proj i x) a ha
  rw [show r.proj i x = 0 from r.bound hx i (lt_of_not_ge hi),map_zero,map_zero,map_zero]

omit [CharP E 2] in
theorem lower (m : ℤ) :
    u.W Z.rep m ≤ extendSpace (intermediate_extends h k) (d.W Y.rep m) := by
  intro x hx
  apply (mem_extendSpace _ _ _).mpr
  intro b p
  rw [← compare_slice h k he hf]
  have hs := (u.split Z.rep).level_stable m (g * elevate E p) x hx
  have hh := lower_vector h k he hf d u hg b hs
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left] at hh

omit hg
variable [Algebra.FiniteType K A]

theorem geometric_change (red : G.Reductive) (m : ℤ) :
    extendSpace (intermediate_extends h k) (d.W Y.rep m) = u.W Z.rep m := by
  obtain ⟨g,ha⟩ := HeightConjugate.extension red d u (IsScalarTower.toAlgHom K L E)
  have hb : ∀ t : Lˣ, g * elevate E (toral d t) * g⁻¹ = toral u (extendUnits E t) := ha
  exact le_antisymm (higher h k he hf d u hb red m) (lower h k he hf d u hb m)

end
end PhaseTwo.HeightField
