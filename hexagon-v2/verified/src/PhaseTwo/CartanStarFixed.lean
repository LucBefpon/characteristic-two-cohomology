import PhaseTwo.CartanStarOrbit

/-! # Recovering the separable field of a label inside an imperfect algebraic closure -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open IntermediateField
section
variable {E L : Type} [Field E] [Field L] [Algebra E L] [Normal E L]

/-- The fixed elements that are separable over the base are precisely its scalars. -/
theorem separable_fixed {x : L} (h : IsSeparable E x)
    (hf : ∀ γ : L ≃ₐ[E] L, γ x = x) : x ∈ Set.range (algebraMap E L) := by
  have hv (f : E⟮x⟯ →ₐ[E] L) : f (AdjoinSimple.gen E x) = x := by
    let γ := AlgEquiv.ofBijective (f.liftNormal L) (AlgHom.normal_bijective E L L _)
    have he := f.liftNormal_commutes L (AdjoinSimple.gen E x)
    rw [AdjoinSimple.algebraMap_gen,Algebra.algebraMap_self_apply] at he
    exact he.symm.trans (hf γ)
  apply mem_bot.mp
  apply finrank_adjoin_simple_eq_one_iff.mp
  rw [adjoin.finrank h.isIntegral,
    ← card_algHom_adjoin_integral E h.isIntegral h ((inferInstance : Normal E L).splits x),
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => ?_⟩,⟨E⟮x⟯.val⟩⟩
  apply adjoin_algHom_ext E
  rintro y hy
  have hyx : y = x := hy
  subst y
  exact (hv f).trans (hv g).symm

end
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

variable [IsGalois K E] [Normal K L]

/-- Restricting to separable elements is essential when K is imperfect. -/
theorem embedded_field (i : d.Λ) (x : L) :
    x ∈ ((u.system red hs).field i).map (IsScalarTower.toAlgHom K E L) ↔
    IsSeparable K x ∧ ∀ σ : L ≃ₐ[K] L, based red F σ i.val = i.val → σ x = x := by
  rw [mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨IsSeparable.map (IsScalarTower.toAlgHom K E L) (RingHom.injective _)
      (IsGalois.separable K y), (field_iff u red hs i y).mp hy⟩
  rintro ⟨hx,hg⟩
  let _ := Normal.tower_top_of_normal K E L
  have hfix (γ : L ≃ₐ[E] L) : γ x = x := by
    apply hg (γ.restrictScalars K)
    have hγ : ∀ b, γ.restrictScalars K (algebraMap E L b) = algebraMap E L ((1:E ≃ₐ[K] E) b) :=
      fun b => γ.commutes b
    rw [based_move u red hs hγ,GaloisBlock.System.move_one]
  obtain ⟨y,hy⟩ := separable_fixed (IsSeparable.tower_top E hx) hfix
  refine ⟨y,(field_iff u red hs i y).mpr ?_,hy⟩
  rw [hy]
  exact hg

end
end PhaseTwo.CartanStar
