import PhaseTwo.NormalOrbitCommutant

/-! # The commutant degree equals the orbit cardinality -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField
variable {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)
    (i : g.Fibre u)

def orbitStabilizer : (g.Fibre u) × (g.stabilizer u i) ≃ (E ≃ₐ[K] E) where
  toFun p := g.between u i p.1 * p.2.val
  invFun σ :=
    let l := g.move u σ i
    (l,⟨(g.between u i l)⁻¹ * σ,g.move_equal u (g.between_apply u i l).symm⟩)
  left_inv := by
    rintro ⟨l,τ⟩
    have h : g.move u (g.between u i l * τ.val) i = l := by
      rw [g.move_mul,(g.mem_stabilizer u).mp τ.property,g.between_apply]
    refine Prod.ext h (Subtype.ext ?_)
    dsimp only
    rw [h,inv_mul_cancel_left]
  right_inv σ := mul_inv_cancel_left _ _

variable [FiniteDimensional K E] [IsGalois K E]

theorem field_degree : Module.finrank K (g.field u i) = Fintype.card (g.Fibre u) := by
  have h := Nat.card_congr (g.orbitStabilizer u i)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := g.Fibre u),
    ← IntermediateField.finrank_fixedField_eq_card,IsGalois.card_aut_eq_finrank] at h
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := g.field u i) (M := E))
  rw [Module.finrank_mul_finrank]
  exact h.symm

include hT in
theorem commutant_degree : Module.finrank K (commutant T) = Fintype.card (g.Fibre u) := by
  obtain ⟨l,hl⟩ := g.onto u
  exact (g.commutantEquiv u hT ⟨l,hl⟩).toLinearEquiv.finrank_eq.trans (g.field_degree u _)

include hT g in
omit [FiniteDimensional K E] in
theorem indecomposable {p : Module.End K (a.space u)}
    (h : T.TestMap T p) (hp : p.comp p = p) : p = 0 ∨ p = 1 := by
  obtain ⟨l,hl⟩ := g.onto u
  let e := g.commutantEquiv u hT ⟨l,hl⟩
  let f : commutant T := ⟨p,mem_commutant_test.mpr h⟩
  have he : e f * (e f - 1) = 0 := by
    rw [mul_sub,← map_mul,show f * f = f from Subtype.ext hp,mul_one,sub_self]
  rcases mul_eq_zero.mp he with h0|h1
  · left
    exact congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm))
  right
  exact congrArg Subtype.val (e.injective ((sub_eq_zero.mp h1).trans (map_one e).symm))

end Grouped
end PhaseTwo.NormalOrbit
