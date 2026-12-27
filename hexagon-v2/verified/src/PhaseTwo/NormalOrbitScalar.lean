import PhaseTwo.NormalOrbitMatrix
import PhaseTwo.NormalOrbitCell

/-! # Semilinear transport of an eigenvalue and faithfulness of one entry -/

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

theorem natural (τ : E ≃ₐ[K] E) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] (f : X →ₗ[K] Y) (x : E ⊗[K] X) :
    τ.toLinearMap.rTensor Y (f.baseChange E x) = f.baseChange E (τ.toLinearMap.rTensor X x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      LinearMap.baseChange_tmul]

theorem component_transfer (τ : E ≃ₐ[K] E) {i l : g.Fibre u}
    (h : g.action τ i.val = l.val) (x : E ⊗[K] a.space u) :
    g.component u l (τ.toLinearMap.rTensor _ x) = 0 ↔ g.component u i x = 0 := by
  rw [g.component_apply,g.component_apply]
  unfold embed
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    ← natural,← h,g.transport]

theorem acts_move {f : Module.End K (a.space u)} {i l : g.Fibre u} {c : E}
    (τ : E ≃ₐ[K] E) (h : g.action τ i.val = l.val) (hc : g.Acts u f i c) :
    g.Acts u f l (τ c) := by
  intro z
  obtain ⟨x,rfl⟩ := (τ.toLinearEquiv.rTensor (a.space u)).surjective z
  have he := g.component_transfer u τ h (f.baseChange E x - c • x)
  rw [map_sub,natural,Isotypic.Grouped.tensor_smul,map_sub,map_smul,sub_eq_zero,
    map_sub,map_smul,sub_eq_zero] at he
  exact he.mpr (hc x)

theorem acts_unique {f : Module.End K (a.space u)} {i : g.Fibre u} {c e : E}
    (hc : g.Acts u f i c) (he : g.Acts u f i e) : c = e := by
  have := s.cells.nontrivial i.val
  obtain ⟨x,hx⟩ := exists_ne (0 : induced d i.val.val.val)
  have h := (hc (g.put u i x)).symm.trans (he _)
  rw [g.component_put] at h
  exact smul_left_injective E hx h

theorem component_one {x : a.space u} (hx : x ≠ 0) (i : g.Fibre u) :
    g.component u i ((1:E) ⊗ₜ[K] x) ≠ 0 := by
  intro h
  apply hx
  apply GaloisProjection.one_injective (K := K) (M := ↥(a.space u)) E
  change (1:E) ⊗ₜ[K] x = (1:E) ⊗ₜ[K] (0 : a.space u)
  rw [TensorProduct.tmul_zero]
  apply g.components_ext
  intro l
  obtain ⟨τ,hτ⟩ := (g.orbit l.val i.val).mp (l.property.trans i.property.symm)
  have he := (g.component_transfer u τ hτ _).mpr h
  rw [LinearMap.rTensor_tmul,show τ.toLinearMap 1 = 1 from map_one τ] at he
  rw [map_zero,he]

theorem acts_one {f : Module.End K (a.space u)} {i : g.Fibre u} {c : E} (hc : g.Acts u f i c)
    (x : a.space u) :
    g.component u i ((1:E) ⊗ₜ[K] f x) = c • g.component u i ((1:E) ⊗ₜ[K] x) := by
  rw [← LinearMap.baseChange_tmul,hc _]

theorem acts_ext {f f' : Module.End K (a.space u)} {i : g.Fibre u} {c : E}
    (hc : g.Acts u f i c) (he : g.Acts u f' i c) : f = f' := by
  apply LinearMap.ext
  intro x
  by_contra h
  apply g.component_one u (sub_ne_zero.mpr h) i
  rw [TensorProduct.tmul_sub,map_sub,g.acts_one u hc,g.acts_one u he,sub_self]

end Grouped
end PhaseTwo.NormalOrbit
