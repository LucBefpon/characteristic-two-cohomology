import PhaseTwo.CharacterStarMove

/-! # The absolute semilinear map on every weight in an induced section space -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
open HeightConjugate
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    {Y : AffineGroup L A} {σ : L ≃ₐ[K] L} (w : Move σ Y) {F : Y.Flag}

section
variable [Infinite L] (d : F.Data) (d' : (w.flag F).Data)

def moveSections (a : F.P) : d.nabla a ≃+ d'.nabla a where
  toFun f := ⟨shift w f.val,(shift_section w d d' _ _).mpr f.property⟩
  invFun f := ⟨(shift w).symm f.val,(shift_section w d d' _ _).mp
    (by rw [AddEquiv.apply_symm_apply]; exact f.property)⟩
  left_inv f := Subtype.ext ((shift w).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((shift w).apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add (shift w) f.val g.val)

theorem moveSections_at (a : F.P) (f : d.nabla a) (g : Y.Point L) :
    (moveSections w d d' a f).val (w.points g) = σ (f.val g) := shift_at w _ _

theorem moveSections_smul (a : F.P) (c : L) (f : d.nabla a) :
    moveSections w d d' a (c • f) = σ c • moveSections w d d' a f := by
  apply Subtype.ext
  funext g
  exact map_mul σ c (f.val (w.points.symm g))

end
variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType L A] (r : Y.Reductive)
    (d : F.Data) (d' : (w.flag F).Data)

theorem member (a b : F.P) (f : d.nabla a) :
    f ∈ d.schemeWeight (d.costandard r a) b ↔
      ∀ t g, f.val ((F.T.τ t)⁻¹ * g) = (character b t : L) * f.val g := by
  rw [d.schemeWeight_eq,d.eig_iff,costandard,Induced.onPoints]
  exact forall_congr' fun _ => ⟨fun h g => congrFun (congrArg Subtype.val h) g,
    fun h => Subtype.ext (funext h)⟩

theorem moveSections_mem (a b : F.P) (f : d.nabla a) :
    moveSections w d d' a f ∈ d'.schemeWeight (d'.costandard r a) b ↔
      f ∈ d.schemeWeight (d.costandard r a) b := by
  rw [member,member]
  constructor
  · intro h t g
    have he := h (torusMap σ t) (w.points g)
    rw [w.flag_chart,← map_inv,← map_mul,moveSections_at,moveSections_at,character_map] at he
    apply σ.injective
    rw [map_mul]
    exact he
  intro h t g
  obtain ⟨g,rfl⟩ := w.points.surjective g
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [w.flag_chart,← map_inv,← map_mul,moveSections_at,moveSections_at,h,map_mul,character_map]
  rfl

def moveWeight (a b : F.P) :
    d.schemeWeight (d.costandard r a) b ≃+ d'.schemeWeight (d'.costandard r a) b where
  toFun f := ⟨moveSections w d d' a f.val,(moveSections_mem w r d d' _ _ _).mpr f.property⟩
  invFun f := ⟨(moveSections w d d' a).symm f.val,(moveSections_mem w r d d' _ _ _).mp
    (by rw [AddEquiv.apply_symm_apply]; exact f.property)⟩
  left_inv f := Subtype.ext ((moveSections w d d' a).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((moveSections w d d' a).apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add (moveSections w d d' a) f.val g.val)

theorem move_rank (a b : F.P) :
    Module.rank L (d.schemeWeight (d.costandard r a) b) =
      Module.rank L (d'.schemeWeight (d'.costandard r a) b) :=
  rank_eq_of_equiv_equiv σ (moveWeight w r d d' a b) σ.bijective fun c f =>
    Subtype.ext (moveSections_smul w d d' a c f.val)

end
end PhaseTwo.CharacterStar
