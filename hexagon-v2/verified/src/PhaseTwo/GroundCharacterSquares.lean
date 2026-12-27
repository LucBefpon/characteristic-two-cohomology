import PhaseTwo.GroundCharacterSection

/-! # Ranks of spaces cut out by squaring induced sections -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

open GroundFiltration Module

omit [Algebra.FiniteType K A] in
theorem square_sections (μ : F.P) {x : L ⊗[K] Relative.Twist K A}
    (hx : x ∈ (induced d μ).baseChange L) :
    ∃ f : d.nabla μ, ∀ g, points G L x g = f.val g ^ 2 := by
  obtain ⟨z,rfl⟩ := hx
  exact values_square d μ z

include hs red in
theorem square_base (μ : F.P) (f : d.nabla μ) :
    ∃ x ∈ (induced d μ).baseChange L, ∀ g, points G L x g = f.val g ^ 2 := by
  obtain ⟨x,hx⟩ := values_surjective red d hs μ f
  exact ⟨_,⟨x,rfl⟩,hx⟩

include red in
theorem square_rank (μ : F.P) (P : Submodule K (Relative.Twist K A)) (U : Submodule L (d.nabla μ))
    (h₁ : ∀ f : U, ∃ x : P.baseChange L, ∀ g, points G L x.val g = f.val.val g ^ 2)
    (h₂ : ∀ x : P.baseChange L, ∃ f : U, ∀ g, points G L x.val g = f.val.val g ^ 2) :
    Module.finrank K P = Module.finrank L U := by
  choose f hf using h₁
  let j : U →+ P.baseChange L := AddMonoidHom.mk' f (by
    intro x y
    apply Subtype.ext
    apply points_injective (G := G) (L := L) red.smooth
    funext g
    change points G L (f (x+y)).val g = points G L ((f x).val + (f y).val) g
    rw [hf,map_add,Pi.add_apply,hf,hf]
    exact add_pow_char (x.val.val g) (y.val.val g) 2)
  have hi : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext g
    apply frobenius_inj L 2
    change f x = f y at h
    change (x.val.val g)^2 = (y.val.val g)^2
    rw [← hf,h,hf]
  have ho : Function.Surjective j := by
    intro x
    obtain ⟨y,hy⟩ := h₂ x
    refine ⟨y,Subtype.ext (points_injective (G := G) (L := L) red.smooth (funext fun g => ?_))⟩
    exact (hf y g).trans (hy g).symm
  let b := AddEquiv.ofBijective j ⟨hi,ho⟩
  have hsm (c : L) (x : U) : b (c • x) = c^2 • b x := by
    apply Subtype.ext
    apply points_injective (G := G) (L := L) red.smooth
    funext g
    change points G L (f (c • x)).val g = points G L (c^2 • (f x).val) g
    rw [hf,map_smul,Pi.smul_apply,smul_eq_mul,hf]
    exact mul_pow c (x.val.val g) 2
  have he := rank_eq_of_equiv_equiv (frobenius L 2) b (frobeniusEquiv L 2).bijective hsm
  have ht : Module.finrank K P = Module.finrank L (P.baseChange L) :=
    ABDimension.finrank_scalar (restrictSpace (Scalar.Extends.original K L (Relative.Twist K A)) P _ (original P))
  rw [ht,Module.finrank,Module.finrank,he]

end
end PhaseTwo.GroundCharacter
