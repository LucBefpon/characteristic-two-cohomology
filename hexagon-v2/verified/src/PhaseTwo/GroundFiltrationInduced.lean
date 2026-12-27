import PhaseTwo.GroundFiltrationSize

/-! # The ground-field induced module embeds semilinearly in its geometric counterpart -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}


open GroundSection

def values (d : F.Data) (μ : F.P) :
    L ⊗[K] induced d μ →ₗ[L] ((G.extendField L).Point L → L) :=
  (points G L).toLinearMap.comp ((induced d μ).subtype.baseChange L)

theorem values_square (d : F.Data) (μ : F.P) (x : L ⊗[K] induced d μ) :
    ∃ f : d.nabla μ, ∀ g, values d μ x g = f.val g ^ 2 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨h,hh⟩ := hy
    refine ⟨f+h,fun g => ?_⟩
    rw [map_add,Pi.add_apply,hf,hh]
    exact (add_pow_char (f.val g) (h.val g) 2).symm
  | tmul c x =>
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    obtain ⟨f,hf,he⟩ := (induced_iff _ _).mp x.property
    refine ⟨b • (⟨f,hf⟩ : d.nabla μ),fun g => ?_⟩
    rw [values,LinearMap.comp_apply,LinearMap.baseChange_tmul,← Scalar.smul_one,map_smul]
    change c * evaluate G L x.val g = (b * f g)^2
    rw [he,mul_pow,hb]

theorem induced_size [Algebra.FiniteType K A] (s : G.Smooth)
    (d : F.Data) (μ : F.P) [Module.Finite L (d.nabla μ)] :
    Module.Finite K (induced d μ) ∧
      Module.finrank K (induced d μ) ≤ Module.finrank L (d.nabla μ) := by
  choose f hf using values_square d μ
  let j : L ⊗[K] induced d μ →+ (d.nabla μ) := AddMonoidHom.mk' f (by
    intro x y
    apply Subtype.ext
    funext g
    apply frobenius_inj L 2
    change (f (x+y)).val g ^ 2 = ((f x).val g + (f y).val g)^2
    rw [← hf,map_add,Pi.add_apply,hf,hf,add_pow_char])
  apply square_bound j
  · intro x y h
    change f x = f y at h
    have he : values d μ x = values d μ y := by
      funext g
      rw [hf,hf,h]
    exact ABDimension.injective_subtype L _ (points_injective s he)
  intro c x
  apply Subtype.ext
  funext g
  apply frobenius_inj L 2
  change (f (c^2 • x)).val g ^ 2 = (c * (f x).val g)^2
  rw [← hf,map_smul,Pi.smul_apply,smul_eq_mul,hf,mul_pow]

end
end PhaseTwo.GroundFiltration
