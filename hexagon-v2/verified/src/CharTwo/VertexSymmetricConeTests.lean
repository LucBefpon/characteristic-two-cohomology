import CharTwo.VertexSymmetricCone
import CharTwo.VertexSymmetricTests

/-!
# The intrinsic restricted cone on test algebras

All test points detect the equation ideal. Reduced test rings identify
the points of its reduction with the same square-zero tangent vectors.
-/

namespace CharTwo.AffineGroup.Cochains
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R)

/-- The scheme cut out by all generator differentials. -/
theorem test_equations (p : R →ₐ[K] S) :
    U.D.equations ≤ RingHom.ker p ↔ tangentSquare (U.points S p) = 0 := by
  rw [← U.chain.equations, Ideal.map_le_iff_le_comap]
  change G.polyD.equations ≤ RingHom.ker (p.comp U.fromQ.toAlgHom) ↔ _
  rw [G.vector_equations]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem test_reduced [IsReduced S] (p : R →ₐ[K] S) :
    U.D.equations.radical ≤ RingHom.ker p ↔ tangentSquare (U.points S p) = 0 := by
  rw [← U.chain.radical, Ideal.map_le_iff_le_comap]
  change G.polyD.equations.radical ≤ RingHom.ker (p.comp U.fromQ.toAlgHom) ↔ _
  rw [G.vector_reduced_equations]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- The reduced restricted cone on any reduced test algebra. -/
def conePoints (S : Type) [CommRing S] [Algebra K S] [IsReduced S] :
    (U.D.Cone →ₐ[K] S) ≃ {v : G.tangentVectors S // tangentSquare v = 0} where
  toFun p := ⟨U.points S (p.comp U.D.restrict), (U.test_reduced _).mp (by
    intro x hx
    have h : U.D.restrict x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact (congrArg p h).trans (map_zero _))⟩
  invFun v := Ideal.Quotient.liftₐ _ ((U.points S).symm v.val) (fun _ hx =>
    (U.test_reduced _).mpr (by rw [Equiv.apply_symm_apply,v.property]) hx)
  left_inv p := by
    apply AlgHom.ext
    intro x
    obtain ⟨a,rfl⟩ := U.D.restrict_surjective x
    exact DFunLike.congr_fun ((U.points S).symm_apply_apply (p.comp U.D.restrict)) a
  right_inv v := Subtype.ext ((U.points S).apply_symm_apply v.val)

theorem conePoints_val [IsReduced S] (p : U.D.Cone →ₐ[K] S) :
    (U.conePoints S p).val = U.points S (p.comp U.D.restrict) := rfl

theorem conePoints_change [IsReduced S] {T : Type} [CommRing T] [Algebra K T]
    (V : G.Cochains T) (p : V.D.Cone →ₐ[K] S) :
    U.conePoints S (p.comp (U.changeChain V).cone.toAlgHom) = V.conePoints S p := by
  apply Subtype.ext
  rw [conePoints_val, conePoints_val, ← U.points_change V]
  apply congrArg (U.points S)
  apply AlgHom.ext
  intro x
  exact congrArg p ((U.changeChain V).cone_restrict x)

theorem conePoints_agree [IsReduced S] (p : U.D.Cone →ₐ[K] S) :
    (U.conePoints S p).val.val =
      (G.conePoints (p.comp U.fromCone.toAlgHom)).val := by
  change G.vector ((p.comp U.D.restrict).comp U.fromQ.toAlgHom) =
    G.vector ((p.comp U.fromCone.toAlgHom).comp G.polyD.restrict)
  apply congrArg G.vector
  exact AlgHom.ext fun x => congrArg p (U.fromCone_restrict x).symm

end
end CharTwo.AffineGroup.Cochains
