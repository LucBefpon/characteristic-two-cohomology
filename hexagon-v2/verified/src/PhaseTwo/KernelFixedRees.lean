import PhaseTwo.KernelFixedExact
import PhaseTwo.HeightLevi

/-! # Rees rings and scheme kernel invariants -/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G}
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : G.AlgebraAction R} {Y : H.AlgebraAction S}
open HeightGraded
variable {J : Increasing K R} {P : Increasing K S}
  {f : R →ₐ[K] S} (hf : J.Preserves P f) (he : Y.Over X π f)
  (href : ∀ m x, f x ∈ P.space m → x ∈ J.space m)
  (hr : f.range = π.kernelFixed Y)
  {Z : G.AlgebraAction J.rees} {W : H.AlgebraAction P.rees}
  (hz : ReesInduced J X Z) (hw : ReesInduced P Y W)

include hw in
theorem coefficient {z : P.rees} (h : z ∈ π.kernelFixed W) (m : ℤ) :
    z.val.coeff m ∈ π.kernelFixed Y := by
  let a := (P.space m).subtype.comp (P.toIndexedAlgebra.component m)
  have ha : W.rep.Intertwines Y.rep a :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u y => (hw u y m).symm
  rw [test_fixed] at h ⊢
  intro D _ _ g hg
  have t := (Representation.intertwines_test _ _ _).mp ha D g ((1 : D) ⊗ₜ[K] z)
  rw [h D g hg,LinearMap.baseChange_tmul] at t
  exact t

include he href hr hz hw

theorem rees_range : hf.reesMap.range = π.kernelFixed W := by
  refine le_antisymm (π.range_le_kernelFixed (HeightLevi.reesMap_over he hf hz hw))
    fun z h => ?_
  rw [← P.toIndexedAlgebra.total z]
  apply Subalgebra.sum_mem
  intro m _
  have hm := coefficient hw h m
  rw [← hr] at hm
  obtain ⟨x,hx⟩ := (AlgHom.mem_range f).mp hm
  have hxm := href m x (hx.symm ▸ (z.property m))
  apply (AlgHom.mem_range _).mpr
  exact ⟨_,(hf.reesMap_incl m ⟨x,hxm⟩).trans
    (congrArg (P.toIndexedAlgebra.incl m) (Subtype.ext hx))⟩

variable [CharP K 2] [Algebra.FiniteType K A]
  (red : H.Reductive) (hπ : CentralIsogeny π)
  {Z' : G.AlgebraAction J.Gr} {W' : H.AlgebraAction P.Gr}

include red hπ in
theorem gr_range (hz' : J.Induced X Z') (hw' : P.Induced Y W')
    (hp : W.Equivariant W' P.proj) :
    hf.grMap.range = π.kernelFixed W' := by
  refine le_antisymm (π.range_le_kernelFixed (X := W') (Y := Z') (f := hf.grMap)
    (HeightLevi.grMap_over (U := J) (V := P) (Z := Z') (W := W') he hf hz' hw'))
    fun z h => ?_
  obtain ⟨x,hx,hxz⟩ := lift_field (X := W) (Y := W') (f := P.proj) red hπ hp h ((AlgHom.mem_range P.proj).mpr
    (P.proj_surjective z))
  rw [← rees_range hf he href hr hz hw] at hx
  obtain ⟨y,rfl⟩ := (AlgHom.mem_range hf.reesMap).mp hx
  exact ⟨J.proj y,hxz⟩

end
end PhaseTwo.KernelExact
