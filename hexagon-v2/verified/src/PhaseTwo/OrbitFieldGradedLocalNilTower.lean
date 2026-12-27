import PhaseTwo.OrbitFieldGradedLocalNilRoots
import PhaseTwo.OrbitFieldGradedLocalCoefficients

/-! # Towers and finite definition of the nilradical -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

variable {M : Type} [Field M] [Algebra K M] [Algebra E M] [Algebra L M]
    [IsScalarTower K E M] [IsScalarTower K L M] [IsScalarTower E L M]

theorem up_comp :
    (up K L M A).comp (up K E L A) = up K E M A := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [RingHom.comp_apply,up_tmul,up_tmul,up_tmul,
      ← IsScalarTower.algebraMap_apply E L M]

theorem nil_trans
    (h : (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A))
    (g : (nilradical (L ⊗[K] A)).map (up K L M A) = nilradical (M ⊗[K] A)) :
    (nilradical (E ⊗[K] A)).map (up K E M A) = nilradical (M ⊗[K] A) := by
  rw [← up_comp (L := L),← Ideal.map_map,h,g]

include M in
theorem nil_down
    (h : (nilradical (E ⊗[K] A)).map (up K E M A) = nilradical (M ⊗[K] A)) :
    (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A) := by
  refine le_antisymm (nil_map_le _) ?_
  intro x hx
  apply (up_extends (L := M)).map_mem_iff.mp
  rw [Ideal.map_map,up_comp,h]
  exact mem_nilradical.mpr ((mem_nilradical.mp hx).map _)

theorem nil_finite (K L A : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A) := by
  classical
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] A)
  obtain ⟨S,hS⟩ := Ideal.fg_of_isNoetherianRing (nilradical (L ⊗[K] A))
  obtain ⟨T,_,hT⟩ := family (S := S) id (fun i _ => defined_top i)
  let D := IntermediateField.adjoin K (T : Set L)
  refine ⟨D,IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral),
    le_antisymm (nil_map_le _) ?_⟩
  rw [← hS]
  apply Ideal.span_le.mpr
  intro x hx
  have hn : x ∈ nilradical (L ⊗[K] A) := by
    rw [← hS]
    exact Ideal.subset_span hx
  obtain ⟨y,hy⟩ := hT D (fun _ hc => IntermediateField.subset_adjoin K _ hc) x hx
  change x = _ at hy
  rw [hy] at hn ⊢
  apply Ideal.mem_map_of_mem
  obtain ⟨n,hn⟩ := mem_nilradical.mp hn
  exact mem_nilradical.mpr ⟨n,(up_extends (L := L)).injective (by rw [map_pow,hn,map_zero])⟩

end
end PhaseTwo.OrbitFieldGradedLocal
