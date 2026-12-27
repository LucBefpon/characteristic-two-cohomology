import QuotAtlasTranslate

/-! The actual orbit-root map is the orbit map of the untwisted action,
with its original marking. Its image uses the reduced stabilizer on all
test rings. Finite type comes from the moved row. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

theorem orbit_eq {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    (hj : X.Equivariant G.leftRegular j) :
    X.orbitAt (G.ε.comp j) = j := by
  have he := hj (1 : G.Point A).eval G.generic⁻¹
  rw [G.leftRegular_point,inv_inv,mul_one] at he
  exact he.symm

theorem original_bounds (e : z = y.comp (Y.act u⁻¹)) (row : Y.OrbitRow z f F D) :
    Y.OrbitBounds y f := by
  apply row.bounds.translate (u := u⁻¹)
  rw [e,inv_inv,AlgHom.comp_assoc,←Y.act_mul,inv_mul_cancel,Y.act_one]
  rfl

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem root_equivariant (s : G.Smooth) (X : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius X.rep)
    (he : X.Equivariant Y (Y.firstInvariants.val.comp f)) :
    (X.untwist s hf).Equivariant G.leftRegular (Y.orbitRoot y f s) := by
  apply equivariant_iff.mpr
  refine (Representation.intertwines_points (G.separating_of_smooth s)
    (X.untwist s hf).rep G.leftRegular.rep (Y.orbitRoot y f s).toLinearMap).mpr ?_
  intro g x
  rw [G.leftRegular_points,act_rep]
  exact (Y.orbitRoot_act y f s X hf he g x).symm

theorem root_image (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) :
    (Y.orbitRoot y f s).range = Y.reducedRight y := by
  rw [(original_bounds e row).root_range s,Y.reducedRight_eq y (G.separating_of_smooth s)]

theorem root_injective (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) :
    Function.Injective (Y.orbitRoot y f s) :=
  Y.orbitRoot_injective y f s (original_bounds e row).detect

theorem source_domain (red : G.Reductive) (row : Y.OrbitRow z f F D) :
    IsDomain (Untwist K C) := by
  let := red.domain
  exact Function.Injective.isDomain (Y.orbitRoot z f red.smooth)
    (Y.orbitRoot_injective z f red.smooth row.bounds.detect)

theorem source_normal (red : G.Reductive) (row : Y.OrbitRow z f F D) :
    IsIntegrallyClosed (Untwist K C) := by
  let := red.domain
  let := red.normal
  let := row.bounds.normal red.smooth
  exact IsIntegrallyClosed.of_equiv (Untwist.of K C)

variable [Algebra.FiniteType K B]

theorem source_finite (red : G.Reductive) (row : Y.OrbitRow z f F D) :
    Algebra.FiniteType K (Untwist K C) := by
  let := row.right_finiteType red.smooth
  let m := (row.squareRoot red.smooth).symm
  exact Algebra.FiniteType.of_surjective m.toAlgHom m.surjective

theorem root_charts (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (X : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius X.rep)
    (he : X.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Covers (Y.orbitRoot y f red.smooth) (charts (Y.orbitRoot y f red.smooth)) := by
  let := source_finite red row
  have hj := orbit_eq (root_equivariant (y := y) red.smooth X hf he)
  have hi := root_injective red.smooth e row
  rw [←hj] at hi ⊢
  exact orbit_cover _ _ red hi

/-- This works even if the chosen point has no open Borel orbit.
Only its translate in the unchanged closure algebra needs an OrbitRow. -/
theorem root_quotient (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (X : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius X.rep)
    (he : X.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Homogeneous (reduced Y y) (parameter G (root_charts red e row X hf he)) := by
  let := red.domain
  let := source_finite red row
  have hj := orbit_eq (root_equivariant (y := y) red.smooth X hf he)
  have hm := parameter_quotient _ _ hj (root_injective red.smooth e row)
    (root_charts red e row X hf he)
  refine ⟨hm.cover,?_⟩
  intro S _ _ x t
  exact ⟨fun h => (fibres red e row x t).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((fibres red e row x t).mpr h)⟩

#print axioms root_equivariant
#print axioms root_image
#print axioms root_quotient

end
end QuotAtlas
