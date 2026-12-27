import PhaseTwo.NormalOrbitOrbit
import PhaseTwo.IsotypicCell

/-! # Isolating one ordinary induced summand in an orbit -/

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

def cell (i : ↥s.support) : Submodule E (E ⊗[K] Piece P Q) where
  carrier := {x | ∀ l, l ≠ i → s.read l (g.change.e x) = 0}
  zero_mem' := fun _ _ => by rw [map_zero,map_zero]
  add_mem' := fun {x y} hx hy l hl => by
    rw [map_add,map_add,hx _ hl,hy _ hl,add_zero]
  smul_mem' := fun b x hx l hl => by
    rw [map_smul,map_smul,hx _ hl,smul_zero]

def cellEquiv (i : ↥s.support) :
    g.cell i ≃ₗ[E] induced d i.val.val := by
  letI : Unique {l : ↥s.support // l = i} := ⟨⟨⟨i,rfl⟩⟩,fun l => Subtype.ext l.property⟩
  let e := g.cutEquiv (fun l => l = i) (g.cell i) (fun _ => Iff.rfl)
  exact e.trans (LinearEquiv.piUnique E (fun l : {l : ↥s.support // l = i} =>
    induced d l.val.val.val))

theorem move_cell (τ : E ≃ₐ[K] E) (i : ↥s.support) (x : g.cell i) :
    τ.toLinearMap.rTensor _ x.val ∈ g.cell (g.action τ i) := by
  intro l hl
  obtain ⟨l,rfl⟩ := (g.action τ).surjective l
  exact (g.transport τ l x.val).mpr (x.property l (fun h => hl (congrArg _ h)))

theorem back_cell (τ : E ≃ₐ[K] E) (i : ↥s.support) (x : g.cell (g.action τ i)) :
    τ.symm.toLinearMap.rTensor _ x.val ∈ g.cell i := by
  have he := g.move_cell τ⁻¹ _ x
  rw [map_inv,show (g.action τ)⁻¹ (g.action τ i) = i from (g.action τ).symm_apply_apply i] at he
  exact he

def moveCell (τ : E ≃ₐ[K] E) (i : ↥s.support) :
    g.cell i ≃+ g.cell (g.action τ i) where
  toFun x := ⟨_,g.move_cell τ i x⟩
  invFun y := ⟨_,g.back_cell τ i y⟩
  left_inv x := Subtype.ext ((τ.toLinearEquiv.rTensor _).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((τ.toLinearEquiv.rTensor _).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (τ.toLinearMap.rTensor _) x.val y.val)


theorem cell_finrank (τ : E ≃ₐ[K] E) (i : ↥s.support) :
    Module.finrank E (g.cell (g.action τ i)) = Module.finrank E (g.cell i) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv τ (g.moveCell τ i) τ.bijective
    (fun b x => Subtype.ext (Isotypic.Grouped.tensor_smul τ b x.val))).symm

theorem induced_rank {i l : ↥s.support} (h : g.index i = g.index l) :
    Module.finrank E (induced d i.val.val) = Module.finrank E (induced d l.val.val) := by
  rw [← (g.cellEquiv i).finrank_eq,← (g.cellEquiv l).finrank_eq]
  obtain ⟨τ,rfl⟩ := (g.orbit i l).mp h
  exact g.cell_finrank τ l

end Grouped
end PhaseTwo.NormalOrbit
