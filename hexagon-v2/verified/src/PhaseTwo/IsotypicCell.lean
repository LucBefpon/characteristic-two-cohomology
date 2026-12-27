import PhaseTwo.IsotypicOrbit

/-! # Semilinear transport of a complete row, including all its copies -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer
namespace Grouped
variable {s} {a : Decomposition V P Q} (g : Grouped j s a)

def cell (i : ↥s.support) : Submodule E (E ⊗[K] Piece P Q) where
  carrier := {x | ∀ l, l ≠ i → ∀ k, s.e (g.change.e x) ⟨l,k⟩ = 0}
  zero_mem' := fun _ _ _ => by rw [map_zero,map_zero]; rfl
  add_mem' := fun {x y} hx hy l hl k => by
    rw [map_add,map_add,Pi.add_apply,hx _ hl,hy _ hl,add_zero]
  smul_mem' := fun b x hx l hl k => by
    rw [map_smul,map_smul,Pi.smul_apply,hx _ hl,smul_zero]

def cellEquiv (i : ↥s.support) :
    g.cell i ≃ₗ[E] (Fin (c i.val) → GroundSection.induced d i.val) := by
  letI : Unique {l : ↥s.support // l = i} := ⟨⟨⟨i,rfl⟩⟩,fun l => Subtype.ext l.property⟩
  let e := g.cutEquiv (fun l => l = i) (g.cell i) (fun _ => Iff.rfl)
  exact e.trans (LinearEquiv.piUnique E (fun l : {l : ↥s.support // l = i} =>
    Fin (c l.val.val) → GroundSection.induced d l.val.val))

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

omit [CharP E 2] in
theorem tensor_smul (τ : E ≃ₐ[K] E) (b : E) (x : E ⊗[K] M) :
    τ.toLinearMap.rTensor _ (b • x) = τ b • τ.toLinearMap.rTensor _ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul a x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul',smul_eq_mul]
    exact congrArg (fun z => z ⊗ₜ[K] x) (map_mul τ b a)

theorem cell_finrank (τ : E ≃ₐ[K] E) (i : ↥s.support) :
    Module.finrank E (g.cell (g.action τ i)) = Module.finrank E (g.cell i) :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv τ (g.moveCell τ i) τ.bijective
    (fun b x => Subtype.ext (tensor_smul τ b x.val))).symm

end Grouped
end
end PhaseTwo.Isotypic
