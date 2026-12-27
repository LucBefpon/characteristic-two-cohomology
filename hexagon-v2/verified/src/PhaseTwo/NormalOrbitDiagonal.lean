import PhaseTwo.NormalOrbitField

/-! # Every scalar fixed by the stabilizer descends to a rational operator -/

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

variable (i : g.Fibre u)

def diagonal (c : g.field u i) : Module.End E (E ⊗[K] a.space u) :=
  (g.extension u).symm.toLinearMap.comp
    (LinearMap.pi fun l : g.Fibre u => (g.between u i l c.val) • g.component u l)

theorem diagonal_entry (c : g.field u i) (x : E ⊗[K] a.space u) (l : g.Fibre u) :
    g.component u l (g.diagonal u i c x) = (g.between u i l c.val) • g.component u l x := by
  change g.extension u ((g.extension u).symm _) l = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem diagonal_commute (c : g.field u i) (τ : E ≃ₐ[K] E) (x : E ⊗[K] a.space u) :
    τ.toLinearMap.rTensor _ (g.diagonal u i c x) =
      g.diagonal u i c (τ.toLinearMap.rTensor _ x) := by
  apply g.components_ext
  intro l
  let k := g.move u τ⁻¹ l
  have h : g.move u τ k = l := by
    unfold k
    rw [← g.move_mul,mul_inv_cancel,g.move_one]
  have he := (g.component_transfer u τ (i := k) (l := l) (congrArg Subtype.val h)
    (g.diagonal u i c x - (g.between u i k c.val) • x)).mpr
      (by rw [map_sub,map_smul,g.diagonal_entry,sub_self])
  rw [map_sub,Isotypic.Grouped.tensor_smul,map_sub,map_smul,sub_eq_zero] at he
  rw [he,g.diagonal_entry,← AlgEquiv.mul_apply]
  apply congrArg (· • _)
  apply g.field_equal u _ c
  rw [g.move_mul,g.between_apply,g.between_apply,h]

include hT in
theorem intertwines_of_acts {f : Module.End K (a.space u)}
    (h : ∀ l : g.Fibre u, ∃ c, g.Acts u f l c) : T.Intertwines T f := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro θ
  suffices he : (T.action θ).comp f = f.comp (T.action θ) from LinearMap.congr_fun he
  apply GaloisProjection.base_injective E
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp]
  apply LinearMap.ext
  intro x
  apply g.components_ext
  intro l
  obtain ⟨c,hc⟩ := h l
  rw [LinearMap.comp_apply,LinearMap.comp_apply,g.component_action u hT,hc _,hc _,
    g.component_action u hT,map_smul]

include hT in
theorem diagonal_descends [IsGalois K E] (c : g.field u i) :
    ∃ f : Module.End K (a.space u), T.Intertwines T f ∧ g.Acts u f i c.val := by
  let p := GaloisProjection.descend _ (g.diagonal_commute u i c)
  have hp (l : g.Fibre u) : g.Acts u p l (g.between u i l c.val) := by
    intro x
    rw [show p.baseChange E = _ from GaloisProjection.descend_base _ (g.diagonal_commute u i c),
      g.diagonal_entry]
  refine ⟨p,g.intertwines_of_acts u hT (fun l => ⟨_,hp l⟩),?_⟩
  have he : g.between u i i c.val = c.val :=
    (g.mem_field u).mp c.property _ (g.between_apply u _ _)
  rw [← he]
  exact hp i

end Grouped
end PhaseTwo.NormalOrbit
