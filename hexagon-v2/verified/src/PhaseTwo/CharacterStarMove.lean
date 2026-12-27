import PhaseTwo.CartanStarBased
import CharTwo.SymbolPairCharacters

/-! # Semilinear transport of regular sections before inner alignment -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
open HeightConjugate
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    {Y : AffineGroup L A} {σ : L ≃ₐ[K] L} (w : Move σ Y) {F : Y.Flag}

def shift : (Y.Point L → L) ≃+ (Y.Point L → L) where
  toFun f g := σ (f (w.points.symm g))
  invFun f g := σ.symm (f (w.points g))
  left_inv f := funext fun g => by simp only [MulEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply]
  right_inv f := funext fun g => by simp only [MulEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  map_add' f h := funext fun g => map_add σ _ _

theorem shift_at (f : Y.Point L → L) (g : Y.Point L) : shift w f (w.points g) = σ (f g) :=
  congrArg (fun x => σ (f x)) (w.points.symm_apply_apply g)

theorem shift_regular (f : Y.Point L → L) :
    shift w f ∈ Y.regular.toLinearMap.range ↔ f ∈ Y.regular.toLinearMap.range := by
  have hu (a : A) : shift w (Y.regular a) = Y.regular (w.coeff a) := by
    funext g
    obtain ⟨g,rfl⟩ := w.points.surjective g
    rw [shift_at]
    exact (w.eval g a).symm
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := w.coeff.surjective a
    exact ⟨a,(shift w).injective ((hu a).trans ha)⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,(hu a).symm⟩

theorem lower (F : Y.Flag) (g : Y.Point L) : w.points g ∈ (w.flag F).Uminus ↔ g ∈ F.Uminus := by
  apply and_congr (w.flag_minus F g)
  apply exists_congr
  intro n
  rw [← map_pow,← map_one w.points,w.points.injective.eq_iff,map_one]

variable [Infinite L] (d : F.Data) (d' : (w.flag F).Data)

theorem covariance (a : F.P) (f : Y.Point L → L) :
    f ∈ d.nabla a ↔ f ∈ Y.regular.toLinearMap.range ∧
      (∀ g, ∀ u ∈ F.Uminus, f (g * u⁻¹) = f g) ∧
      ∀ g t, f (g * (F.T.τ t)⁻¹) = (character a t : L) * f g := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h g t
    have he := h g (F.T.τ t) ⟨t,rfl⟩
    change _ = F.T.χ a (F.T.τ t) * f g at he
    rwa [F.T.χ_apply] at he
  rintro h g _ ⟨t,rfl⟩
  change _ = F.T.χ a (F.T.τ t) * f g
  rw [F.T.χ_apply,h]

theorem shift_section (a : F.P) (f : Y.Point L → L) :
    shift w f ∈ d'.nabla a ↔ f ∈ d.nabla a := by
  rw [covariance d',covariance d,shift_regular]
  apply and_congr_right
  intro _
  apply and_congr
  · constructor
    · intro h g u hu
      have he := h (w.points g) (w.points u) ((lower w F u).mpr hu)
      rwa [← map_inv,← map_mul,shift_at,shift_at,σ.injective.eq_iff] at he
    intro h g u hu
    obtain ⟨g,rfl⟩ := w.points.surjective g
    obtain ⟨u,rfl⟩ := w.points.surjective u
    rw [← map_inv,← map_mul,shift_at,shift_at,h g u ((lower w F u).mp hu)]
  constructor
  · intro h g t
    have he := h (w.points g) (torusMap σ t)
    rw [w.flag_chart,← map_inv,← map_mul,shift_at,shift_at,character_map] at he
    apply σ.injective
    rw [map_mul]
    exact he
  intro h g t
  obtain ⟨g,rfl⟩ := w.points.surjective g
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [w.flag_chart,← map_inv,← map_mul,shift_at,shift_at,h,map_mul,character_map]
  rfl

end
end PhaseTwo.CharacterStar
