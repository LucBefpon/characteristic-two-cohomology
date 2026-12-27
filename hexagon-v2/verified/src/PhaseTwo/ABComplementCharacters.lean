import PhaseTwo.ABComplementDivisible

/-! # The character lattice of the image of a torus -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {s : ℕ} {f : TorusPoints K r →* G.Point K}


def imageCharacters (f : TorusPoints K r →* G.Point K) : AddSubgroup (Lattice r) where
  carrier := {i | ∃ a : A, ∀ t, (f t).eval a = (character i t : K)}
  zero_mem' := ⟨1,fun t => by rw [map_one,character_zero,Units.val_one]⟩
  add_mem' := by
    rintro i j ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun t => by rw [map_mul,ha,hb,character_add,Units.val_mul]⟩
  neg_mem' := by
    rintro i ⟨a,ha⟩
    exact ⟨G.σ a,fun t => by rw [← Point.inv_eval,← map_inv,ha,character_inv,character_neg]⟩

/-- Translation extracts each individual nonzero Laurent coefficient
of a regular function as another regular function on the same image.
The argument works for inseparable torus maps. -/
theorem weight_in_image [Infinite K] {a : A} {E : Finset (Lattice r)}
    {c : Lattice r → K} (h : ∀ t, (f t).eval a = ∑ i ∈ E, c i * (character i t : K))
    {i : Lattice r} (hi : i ∈ E) (hc : c i ≠ 0) : i ∈ imageCharacters f := by
  let F : A →ₐ[K] TorusPoints K r → K := AlgHom.pi fun t => (f t).eval
  let N := LinearMap.range F.toLinearMap
  let v : Lattice r → TorusPoints K r → K := fun i t => c i * (character i t : K)
  have hv (t : TorusPoints K r) : ∑ j ∈ E, (character j t : K) • v j ∈ N := by
    refine ⟨G.regularL (f t)⁻¹ a,?_⟩
    funext z
    change G.regular (G.regularL (f t)⁻¹ a) (f z) = _
    rw [G.regular_left,inv_inv,← map_mul,G.regular_apply,h,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,character_mul,Units.val_mul]
    exact mul_left_comm _ _ _
  have hz : N.mkQ (v i) = 0 := by
    apply Lattice.coefficient_zero (K := K) E (fun j => N.mkQ (v j)) _ i hi
    intro t
    simpa only [map_sum,map_smul] using
      (show N.mkQ (∑ j ∈ E, (character j t : K) • v j) = 0 from
        (Submodule.Quotient.mk_eq_zero N).mpr (hv t))
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero N).mp hz
  refine ⟨(c i)⁻¹ • b,fun t => ?_⟩
  rw [map_smul,smul_eq_mul,show (f t).eval b = _ from congrFun hb t]
  exact inv_mul_cancel_left₀ hc _

theorem restricted_support [Infinite K] (hf : Torus.LaurentFamily f) (a : A) :
    ∃ (E : Finset (Lattice r)) (c : Lattice r → K),
      (∀ i ∈ E, i ∈ imageCharacters f) ∧
      ∀ t, (f t).eval a = ∑ i ∈ E, c i * (character i t : K) := by
  classical
  obtain ⟨E,c,h⟩ := hf a
  refine ⟨E.filter (fun j => c j ≠ 0),c,fun j hj =>
    weight_in_image h (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2,fun t => ?_⟩
  rw [h]
  exact (Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn => by
    rw [show c i = 0 from by_contra fun hc => hn (Finset.mem_filter.mpr ⟨hi,hc⟩),zero_mul])).symm

end
end PhaseTwo.ABComplement
