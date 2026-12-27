import CharTwo.LocalTorusCell
import CharTwo.SymbolCommonTranslate
import CharTwo.LocalGeometricGroup

/-! # The integral group and common translates of the dense cell -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {r : ℕ} {T : H.Torus r} {η : Lattice r}

theorem integral_cell [Algebra.FiniteType L B] [Infinite L]
    (hd : ∀ a : B, (∀ g ∈ T.cell η, g.eval a = 0) → a = 0) : IsDomain B := by
  let J := T.half η ⊔ T.half (-η)
  have hc := Hull.connected_sup (T.half_connected η) (T.half_connected (-η))
  let := Hull.domain J hc
  apply Function.Injective.isDomain (Hull.π J)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply hd
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (Hull.zero_iff J a).mp ha _ (J.mul_mem
    ((show T.half η ≤ J from le_sup_left) hx) ((show T.half (-η) ≤ J from le_sup_right) hy))

theorem move_to_opposite [Algebra.FiniteType L B] [IsAlgClosed L] [IsDomain B]
    (sep : H.separating) (hd : ∀ a : B, (∀ g ∈ T.cell η, g.eval a = 0) → a = 0)
    (g : H.Point L) : ∃ p ∈ T.half η, ∃ x ∈ T.half η, p⁻¹*g*x ∈ T.half (-η) := by
  have hc : H.Connected ((⊤ : Subgroup (H.Point L)) : Set (H.Point L)) := sep.geometric L
  have he (a : B) : (∀ g ∈ T.cell η, g.eval a = 0) ↔
      ∀ g ∈ (⊤ : Subgroup (H.Point L)), g.eval a = 0 :=
    ⟨fun h g _ => by rw [hd _ h,map_zero],fun h g _ => h g (Subgroup.mem_top _)⟩
  obtain ⟨_,⟨p,hp,q,hq,rfl⟩,_,⟨x,hx,y,hy,rfl⟩,e⟩ :=
    (T.cell_parametrized η).translate hc he (Subgroup.mem_top g)
  dsimp only at e
  have eq : p⁻¹*g*x = q*y⁻¹ := by
    rw [mul_assoc,← mul_left_inj y,inv_mul_cancel_right,mul_assoc,mul_assoc,← e,inv_mul_cancel_left]
  exact ⟨p,hp,x,hx,eq.symm ▸ (T.half (-η)).mul_mem hq ((T.half (-η)).inv_mem hy)⟩

#print axioms integral_cell
#print axioms move_to_opposite
end PhaseTwo.Manuscript.Forms.Construction
