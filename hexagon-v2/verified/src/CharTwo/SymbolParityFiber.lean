import CharTwo.SymbolParityDichotomy
import CharTwo.SymbolParityForms

/-! # The parity morphism gives the full scalar kernel of SL₂ → PGL₂ -/
noncomputable section
namespace CharTwo.PGL2
open AffineGroup
set_option autoImplicit false

variable {K R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing R] [Algebra K R] {F : (S K).Flag} (d : F.Data)

theorem sl_zeta_closed : d.zetaHom.ClosedImmersion := by
  apply d.zetaHom_immersion (a := SL2.ω d)
  rw [SL2.height,SL2.degree_ω,Int.even_iff]
  decide

theorem sl_zeta_range : (d.zetaHom.point (R := R)).range = ((projection K).point (R := R)).ker := by
  rw [kernel_center]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact d.zetaHom_central (SL2.reductive K) x
  rw [← kernel_center]
  intro x hx
  obtain ⟨t,⟨hs,ht⟩,_⟩ := (kernel K x).mp hx
  let z : rootsOfUnity 2 R := rootsOfUnity.mkOfPowEq t hs
  refine ⟨(MuTwo.points K R).symm z,?_⟩
  rw [d.zetaHom_point,MulEquiv.apply_symm_apply]
  apply (SL2.points K R).injective
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [sl_zeta,ht]
  rfl

theorem projection_zeta {J : (group K).Flag} (e : J.Data) (x : (MuTwo.group K).Point R) :
    (projection K).point (d.zetaHom.point x) = e.zetaHom.point x := by
  rw [e.zetaHom_point,pgl_zeta]
  exact MonoidHom.mem_ker.mp (by rw [← sl_zeta_range d]; exact ⟨x,rfl⟩)

end CharTwo.PGL2
