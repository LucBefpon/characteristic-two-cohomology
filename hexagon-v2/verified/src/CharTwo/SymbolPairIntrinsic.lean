import CharTwo.SymbolPairCoordinates

/-!
# Intrinsic height filtration and untwisted comparison of actions

For two pairs on one group the filtrations are equal as actual submodules.
The canonical coordinate change therefore preserves height even if it
does not carry one pair to the other. The corresponding comparison on
sections uses a right translation to commute with the original left action.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {X : G.Representation N} {Y : H.Representation M} {u : M ≃ₗ[K] N}

def pointAction (V : H.Representation M) (g : H.Point K) : M ≃ₗ[K] M :=
  LinearEquiv.ofLinearMap (V.onPoints g) (V.onPoints g⁻¹)
    (by change V.onPoints g * V.onPoints g⁻¹ = 1;rw [←map_mul,mul_inv_cancel,map_one])
    (by change V.onPoints g⁻¹ * V.onPoints g = 1;rw [←map_mul,inv_mul_cancel,map_one])

variable {i}

theorem Intertwines.adjust (h : i.Intertwines X Y u) (g : H.Point K) :
    (i.thenIso (inner g)).Intertwines X Y ((pointAction Y g).trans u) := by
  intro x v
  change X.onPoints x (u (Y.onPoints g v)) =
    u (Y.onPoints g (Y.onPoints ((conjugate g).point (i.hom.point x)) v))
  rw [h,conjugate_at,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem Intertwines.unadjust {g : H.Point K}
    (h : (i.thenIso (inner g)).Intertwines X Y u) :
    i.Intertwines X Y ((pointAction Y g⁻¹).trans u) := by
  intro x v
  change X.onPoints x (u (Y.onPoints g⁻¹ v)) = u (Y.onPoints g⁻¹ (Y.onPoints (i.hom.point x) v))
  rw [h]
  change u (Y.onPoints ((conjugate g).point (i.hom.point x)) (Y.onPoints g⁻¹ v)) = _
  rw [conjugate_at,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    mul_inv_cancel_right]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {F : G.Flag} {J : H.Flag} (t : H.Reductive) (b : F.Data) (d : J.Data)

include t in
theorem Intertwines.height (h : i.Intertwines X Y u) (m : ℤ) (x : M) :
    u x ∈ b.W X m ↔ x ∈ d.W Y m := by
  obtain ⟨g,⟨c⟩⟩ := i.adjust t F J
  have he := c.W b d (h.adjust g) m (Y.onPoints g⁻¹ x)
  change u (Y.onPoints g (Y.onPoints g⁻¹ x)) ∈ b.W X m ↔ _ at he
  have e : Y.onPoints g (Y.onPoints g⁻¹ x) = x := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  rw [e] at he
  exact he.trans ⟨fun hx => e ▸ (d.split Y).level_stable _ g _ hx,
    fun hx => (d.split Y).level_stable _ g⁻¹ x hx⟩

include t in
theorem same_height {E : H.Flag} (a : E.Data) (V : H.Representation M) :
    a.W V = d.W V := by
  have he : (identity H).Intertwines V V (LinearEquiv.refl K M) := fun _ _ => rfl
  exact funext fun m => Submodule.ext fun x => he.height t a d m x

variable [Algebra.FiniteType K A] (s : G.Reductive)

include s t in
theorem ext_height (i : G.Isomorphism H) (m : ℤ) (x : Untwist K H.FirstExt) :
    i.extU x ∈ b.W (G.extUntwist s.smooth).rep m ↔ x ∈ d.W (H.extUntwist t.smooth).rep m :=
  (i.ext_intertwines s t).height t b d m x

include s t in
theorem tate_height (i : G.Isomorphism H) (m : ℤ) (x : Untwist K H.T) :
    i.tateU x ∈ b.W (G.tateUntwist s.smooth).rep m ↔ x ∈ d.W (H.tateUntwist t.smooth).rep m :=
  (i.tate_intertwines s t).height t b d m x

namespace Alignment
variable {g : H.Point K} (c : (i.thenIso (inner g)).Alignment F J)

def translatedSections (a : J.P) : d.nabla a ≃ₗ[K] b.nabla (c.e a) :=
  (pointAction (d.costandard t a) g⁻¹).trans (c.sections b d s t a)

theorem translatedSections_apply (a : J.P) (x : d.nabla a) (y : G.Point K) :
    (c.translatedSections t b d s a x).val y = x.val (i.hom.point y*g) := by
  change (c.sections b d s t a ((d.costandard t a).onPoints g⁻¹ x)).val y = _
  rw [c.sections_apply,Flag.Data.costandard,Induced.onPoints,inducedAct_apply]
  change x.val ((g⁻¹)⁻¹*(conjugate g).point (i.hom.point y)) = _
  rw [conjugate_at,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem translatedSections_intertwines (a : J.P) :
    i.Intertwines (b.costandard s (c.e a)) (d.costandard t a) (c.translatedSections t b d s a) :=
  Intertwines.unadjust (c.translates b d s t a)

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
