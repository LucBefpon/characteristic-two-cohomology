import CharTwo.SymbolPGLNatural

/-!
# The conjugation matrices on the two generators of SL₂ cohomology

In characteristic two the linear terms in the trace cancel. The
remaining matrix coefficients are squares, with their roots fixed
by the convention of the action on functions.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

def coefficient : Fin 2 → Fin 2 → A K := !![SL2.e K,SL2.b K;SL2.c K,SL2.a K]

theorem conjugate_off (g : (S K).Point K) (i : Fin 2) :
    (conjugate g).pull (SL2.off K i) =
      (g.eval (coefficient K i 0))^2 • SL2.b K + (g.eval (coefficient K i 1))^2 • SL2.c K +
        (g.eval (coefficient K i 0) * g.eval (coefficient K i 1)) • SL2.t K := by
  apply (S K).separating_of_smooth (SL2.reductive K).smooth
  intro y
  rw [←Hom.point_eval,conjugate_at,map_add,map_add,map_smul,map_smul,map_smul,
    SL2.t,map_add,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have he (j k : Fin 2) :
      (g⁻¹*y*g).eval (SL2.entry K j k) =
      (g.eval ((S K).σ (SL2.entry K j 0))*y.eval (SL2.entry K 0 0) +
        g.eval ((S K).σ (SL2.entry K j 1))*y.eval (SL2.entry K 1 0)) * g.eval (SL2.entry K 0 k) +
      (g.eval ((S K).σ (SL2.entry K j 0))*y.eval (SL2.entry K 0 1) +
        g.eval ((S K).σ (SL2.entry K j 1))*y.eval (SL2.entry K 1 1)) * g.eval (SL2.entry K 1 k) := by
    rw [←SL2.points_entry,map_mul,map_mul,SL2.mul_apply,SL2.mul_apply,SL2.mul_apply]
    simp only [SL2.points_entry,Point.inv_eval]
  fin_cases i
  · change (g⁻¹*y*g).eval (SL2.entry K 0 1) = _
    rw [he,SL2.σ_a,SL2.σ_b]
    dsimp [coefficient,SL2.a,SL2.b,SL2.c,SL2.e]
    ring
  · change (g⁻¹*y*g).eval (SL2.entry K 1 0) = _
    rw [he,SL2.σ_c,SL2.σ_e]
    dsimp [coefficient,SL2.a,SL2.b,SL2.c,SL2.e]
    ring

theorem pull_off (g : (S K).Point K) (i : Fin 2) :
    (conjugate g).pullQ (SL2.z K i).val =
      (g.eval (coefficient K i 0))^2 • (SL2.z K 0).val +
        (g.eval (coefficient K i 1))^2 • (SL2.z K 1).val := by
  change (conjugate g).pullQ ((S K).linearJet (SL2.off K i)) = _
  have ht : (S K).linearJet (SL2.t K) = 0 := by
    rw [SL2.t,map_add,SL2.jet_e]
    exact twice K _
  rw [Hom.pullQ_linearJet,conjugate_off,map_add,map_add,map_smul,map_smul,map_smul,
    ht,smul_zero,add_zero]
  rfl

abbrev slGenerator (i : Fin 2) := SL2.cohomology K (X i)

omit [CharP K 2] [IsAlgClosed K] in
theorem linear_pair {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (f : M →ₗ[K] N) (hf : Function.Injective f) (a b : K) (z x y : M)
    (he : f z = a • f x + b • f y) : z = a • x + b • y :=
  hf (he.trans (by rw [map_add,map_smul,map_smul]))

abbrev slEvaluation : (S K).FirstExt →ₐ[K] (S K).Cone :=
  ((S K).coneAction (SL2.reductive K).smooth).firstInvariants.val.comp
    (SL2.reductive K).maps.cup.toAlgHom

omit [IsAlgClosed K] in
theorem slEvaluation_injective : Function.Injective (slEvaluation K) :=
  fun _ _ e => (SL2.reductive K).maps.cup.injective (Subtype.ext e)

omit [IsAlgClosed K] in
theorem slEvaluation_action (g : (S K).Point K) (z : (S K).FirstExt) :
    slEvaluation K ((S K).extAction.act g z) =
      (conjugate g).pullN (slEvaluation K z) := by
  rw [ext_action_field]
  exact congrArg Subtype.val ((SL2.reductive K).extEvaluation_natural
    (SL2.reductive K) (conjugate g) z)

omit [IsAlgClosed K] in
theorem slEvaluation_generator (i : Fin 2) :
    slEvaluation K (slGenerator K i) = (S K).polyD.restrict (SL2.z K i).val :=
  SL2.generator_value K i

theorem conjugate_generator (g : (S K).Point K) (i : Fin 2) :
    (S K).extAction.act g (slGenerator K i) =
      (g.eval (coefficient K i 0))^2 • slGenerator K 0 +
        (g.eval (coefficient K i 1))^2 • slGenerator K 1 := by
  apply linear_pair K (slEvaluation K).toLinearMap (slEvaluation_injective K)
  simp only [AlgHom.toLinearMap_apply,slEvaluation_action,slEvaluation_generator]
  change (S K).polyD.restrict ((conjugate g).pullQ (SL2.z K i).val) = _
  rw [pull_off,map_add,map_smul,map_smul]

end
end CharTwo.PGL2
