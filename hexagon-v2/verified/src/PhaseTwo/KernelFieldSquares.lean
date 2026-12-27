import PhaseTwo.KernelFieldFiber

/-! # The two stabilizers always agree up to Frobenius -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) {x : Null G} {y : Invol G} (hp : Pair red x y)
open SquarePair

omit [Algebra.FiniteType K A] in
theorem square_ideal {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (X : G.AlgebraAction B) (Y : G.AlgebraAction C) (p : B →ₐ[K] K) (q : C →ₐ[K] K)
    (f : B → C) (hf : ∀ b, q (f b) = (p b)^2)
    (he : ∀ b, Y.orbitAt q (f b) = (X.orbitAt p b)^2)
    {a : A} (ha : a ∈ (X.schemeStabilizer p).ideal) :
    a^2 ∈ (Y.schemeStabilizer q).ideal := by
  nontriviality A
  let := CharP.of_ringHom_of_ne_zero (algebraMap K A) 2 (by decide)
  change a ∈ Submodule.span A (Set.range fun b : B =>
    X.orbitAt p b - algebraMap K A (p b)) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    rw [sub_pow_char,← map_pow (algebraMap K A),← he,← hf]
    exact Ideal.subset_span (Set.mem_range_self (f b))
  | zero => rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]; exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [add_pow_char]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul,mul_pow]; exact Ideal.mul_mem_left _ _ ha

include hp
theorem orbit_pair :
    Paired red ((G.coneAction red.smooth).orbitAt (atNull x))
      ((G.involutionAction red.smooth).orbitAt (involutionEval y.val y.property)) :=
  (Paired.map hp (Algebra.ofId K A)).act G.generic⁻¹

theorem lie_squares {a : A} (ha : a ∈ (LieStab red x).ideal) :
    a^2 ∈ (GroupStab red y).ideal :=
  square_ideal _ _ _ _ (backward red) (Paired.backward_eq hp) (orbit_pair red hp).backward_eq ha

theorem group_squares {a : A} (ha : a ∈ (GroupStab red y).ideal) :
    a^2 ∈ (LieStab red x).ideal :=
  square_ideal _ _ _ _ (forward red) (Paired.forward_eq hp) (orbit_pair red hp).forward_eq ha

theorem same_radical :
    (LieStab red x).ideal.radical = (GroupStab red y).ideal.radical := by
  apply le_antisymm
  · apply Ideal.radical_le_radical_iff.mpr
    exact fun _ h => ⟨2,lie_squares red hp h⟩
  apply Ideal.radical_le_radical_iff.mpr
  exact fun _ h => ⟨2,group_squares red hp h⟩

theorem reduced_points (R : Type) [CommRing R] [Algebra K R] [IsReduced R] :
    (LieStab red x).points R = (GroupStab red y).points R := by
  apply Subgroup.ext
  intro g
  let u := (Algebra.ofId K R).comp (atNull x)
  let v := (Algebra.ofId K R).comp (involutionEval y.val y.property)
  have h : Paired red u v := Paired.map hp _
  have e := h.act g⁻¹
  change (G.coneAction red.smooth).point u g⁻¹ = u ↔
    (G.involutionAction red.smooth).point v g⁻¹ = v
  constructor
  · intro hu
    rw [hu] at e
    exact e.right h
  intro hv
  rw [hv] at e
  exact e.left h

end
end PhaseTwo.KernelField
