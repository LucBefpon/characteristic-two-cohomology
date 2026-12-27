import PhaseTwo.HeightGradedAction

/-! # The rational action on the associated graded over an arbitrary field -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {U : Increasing K R} {X : G.AlgebraAction R}

namespace ReesInduced
variable {Z : G.AlgebraAction U.rees} (h : ReesInduced U X Z)

include h
theorem stable : Stable U X := by
  intro m x hx u
  have hy := (Z.rep.action u (U.toIndexedAlgebra.incl m ⟨x,hx⟩)).property m
  rw [h,IndexedAlgebra.incl_val,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] at hy
  exact hy

theorem incl (m : ℤ) (x : U.space m) (u : G.Dual) :
    Z.rep.action u (U.toIndexedAlgebra.incl m x) =
      U.toIndexedAlgebra.incl m ⟨_,h.stable m x.val x.property u⟩ := by
  apply rees_ext
  intro n
  rw [h,IndexedAlgebra.incl_val,IndexedAlgebra.incl_val,
    AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
  by_cases hn : n = m
  · subst n
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne hn,Finsupp.single_eq_of_ne hn,map_zero]

theorem shift (u : G.Dual) (z : U.rees) (hz : z ∈ U.shift) :
    Z.rep.action u z ∈ U.shift := by
  intro m
  rw [h]
  exact h.stable _ _ (hz m) u

theorem quotient :
    ∃ Y : G.AlgebraAction U.Gr, U.Induced X Y ∧ Z.Equivariant Y U.proj := by
  have hq (u : G.Dual) (z : U.rees) (hz : U.proj z = 0) :
      U.proj (Z.rep.action u z) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h.shift u z (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  obtain ⟨Y,hY⟩ := AlgebraAction.exists_of_surjective (C := U.Gr) Z U.proj U.proj_surjective hq
  refine ⟨Y,?_,hY⟩
  intro m x u
  exact ⟨_,(hY.on_rep u (U.toIndexedAlgebra.incl m x)).trans
    (congrArg U.proj (h.incl m x u))⟩

theorem unique {T : G.AlgebraAction U.rees} (k : ReesInduced U X T) : Z.ρ = T.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Z.rep.action u z = T.rep.action u z
  exact rees_ext fun m => (h u z m).trans (k u z m).symm

end ReesInduced

theorem induced_exists (h : Stable U X) : ∃ Y : G.AlgebraAction U.Gr, U.Induced X Y := by
  obtain ⟨Z,hZ⟩ := rees_exists h
  obtain ⟨Y,hY,_⟩ := hZ.quotient
  exact ⟨Y,hY⟩

end
end PhaseTwo.HeightGraded
