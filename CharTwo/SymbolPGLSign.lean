import CharTwo.SymbolPGLConjugate
import CharTwo.SymbolPGLPairAction

/-!
# The central character of the two SL₂ generators

The cohomology action has square matrix coefficients. In its inverse
scalar twist a scalar matrix acts by that scalar. These assertions
hold on every test algebra, including algebras with nilpotents.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
  {R : Type} [CommRing R] [Algebra K R]

abbrev SLUntwisted := Untwist K (S K).FirstExt
abbrev slUntwist := (S K).extUntwist (SL2.reductive K).smooth
def untwisted : P K ≃+* SLUntwisted K := (SL2.cohomology K).toRingEquiv.trans (Untwist.of K (S K).FirstExt)

theorem test_generator (p : (S K).FirstExt →ₐ[K] R) (g : (S K).Point R) (i : Fin 2) :
    (S K).extAction.point p g (slGenerator K i) =
      p (slGenerator K 0) * (g.eval (coefficient K i 0))^2 +
      p (slGenerator K 1) * (g.eval (coefficient K i 1))^2 :=
  Pair.test_square (S K).extAction (slGenerator K i) (slGenerator K 0) (slGenerator K 1)
    (coefficient K i 0) (coefficient K i 1) ((S K).separating_of_smooth (SL2.reductive K).smooth)
    (fun z => conjugate_generator K z i) p g

theorem test_untwist (p : SLUntwisted K →ₐ[K] R) (g : (S K).Point R) (i : Fin 2) :
    (slUntwist K).point p g (untwisted K (X i)) =
      p (untwisted K (X 0)) * g.eval (coefficient K i 0) +
      p (untwisted K (X 1)) * g.eval (coefficient K i 1) :=
  Pair.untwist_test (S K).extAction (slGenerator K i) (slGenerator K 0) (slGenerator K 1)
    (coefficient K i 0) (coefficient K i 1) (SL2.reductive K).smooth
    (((S K).extAction.frobenius_factor_iff (SL2.reductive K).smooth).mpr
      ((S K).extAction_frobenius (SL2.reductive K).smooth))
    (fun z => conjugate_generator K z i) p g

variable {g : (S K).Point R} {t : R}
    (ht : ∀ i j : Fin 2, SL2.points K R g i j = t * (1 : SL2.Mat R) i j)

include ht in
omit [CharP K 2] [IsAlgClosed K] in
theorem central_coefficients (i : Fin 2) :
    g.eval (coefficient K i 0) = (if i = 0 then t else 0) ∧
    g.eval (coefficient K i 1) = (if i = 1 then t else 0) := by
  fin_cases i
  · exact ⟨(ht 1 1).trans (mul_one t),(ht 0 1).trans (mul_zero t)⟩
  · exact ⟨(ht 1 0).trans (mul_zero t),(ht 0 0).trans (mul_one t)⟩

include ht in
theorem central_generator (hs : t^2 = 1) (p : (S K).FirstExt →ₐ[K] R) (i : Fin 2) :
    (S K).extAction.point p g (slGenerator K i) = p (slGenerator K i) := by
  rw [test_generator,(central_coefficients K ht i).1,(central_coefficients K ht i).2]
  fin_cases i <;> simp [hs]

include ht in
theorem sign_generator (p : SLUntwisted K →ₐ[K] R) (i : Fin 2) :
    (slUntwist K).point p g (untwisted K (X i)) = t * p (untwisted K (X i)) := by
  rw [test_untwist,(central_coefficients K ht i).1,(central_coefficients K ht i).2]
  fin_cases i <;> simp [mul_comm]

theorem kernel_fixes_ext (hg : (projection K).point g = 1)
    (p : (S K).FirstExt →ₐ[K] R) :
    (S K).extAction.point p g = p := by
  obtain ⟨t,⟨hs,ht⟩,_⟩ := (kernel K g).mp hg
  have h : ((S K).extAction.point p g).comp (SL2.cohomology K).toAlgHom =
      p.comp (SL2.cohomology K).toAlgHom := by
    apply MvPolynomial.algHom_ext
    exact central_generator K ht hs p
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := (SL2.cohomology K).surjective y
  exact DFunLike.congr_fun h x

end
end CharTwo.PGL2
