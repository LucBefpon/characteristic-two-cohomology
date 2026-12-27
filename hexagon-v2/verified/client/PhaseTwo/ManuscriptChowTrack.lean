import PhaseTwo.ManuscriptChowPath

/-!
# The fiber product over a polynomial path
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open CharTwo.OrbitOpen Polynomial
variable [Algebra F R] [Algebra F A] [Algebra F B]
    {i : R →ₐ[F] A} {γ : R →ₐ[F] F[X]} {u : A →ₐ[F] B} {t : B} {s : R}

open Algebra.TensorProduct

theorem track (h : BasicOn i s) (γ : R →ₐ[F] F[X]) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra F B) (u : A →ₐ[F] B) (t : B), Track i γ u t s := by
  let := i.toAlgebra
  let := γ.toAlgebra
  let : IsScalarTower F R A := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let : IsScalarTower F R F[X] := IsScalarTower.of_algebraMap_eq fun x => (γ.commutes x).symm
  let V := F[X] ⊗[R] A
  let m : F[X] →ₐ[F] V := IsScalarTower.toAlgHom _ _ _
  let u : A →ₐ[F] V := (includeRight : A →ₐ[R] V).restrictScalars F
  let t := m X
  have ht : algebraMap F[X] V X = t := rfl
  have hm : aeval t = m := by
    apply Polynomial.algHom_ext
    exact aeval_X _
  refine ⟨V,inferInstance,inferInstance,u,t,⟨?_,?_,?_,?_⟩⟩
  · intro U hu hg y
    induction y using TensorProduct.inductionOn with
    | add _ _ hp hq => exact U.add_mem hp hq
    | tmul p a =>
      have he : p ⊗ₜ[R] a = m p * u a := by
        change _ = (p ⊗ₜ[R] (1 : A))*((1 : F[X]) ⊗ₜ[R] a)
        rw [tmul_mul_tmul,mul_one,one_mul]
      rw [he]
      exact U.mul_mem (track_variables ht U hu p) (hg a)
  · rw [hm]
    apply AlgHom.ext
    intro x
    change (1 : F[X]) ⊗ₜ[R] algebraMap R A x = algebraMap R F[X] x ⊗ₜ[R] (1 : A)
    rw [Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
  · intro C _ _ q v hv
    let g := aeval (R := F) v
    let := (q.comp i).toAlgebra
    let : IsScalarTower F R C := IsScalarTower.of_algebraMap_eq fun a => ((q.comp i).commutes a).symm
    let w : F[X] →ₐ[R] C := { g.toRingHom with
      commutes' := fun a => (DFunLike.congr_fun hv a).symm }
    let p : A →ₐ[R] C := { q.toRingHom with commutes' := fun _ => rfl }
    let l := Algebra.TensorProduct.lift w p (fun _ _ => Commute.all _ _)
    refine ⟨l.restrictScalars F,?_,?_⟩
    · apply AlgHom.ext
      intro a
      change l (1 ⊗ₜ[R] a) = q a
      unfold l
      rw [lift_tmul,map_one,one_mul]
      rfl
    change l (X ⊗ₜ[R] (1 : A)) = v
    unfold l
    rw [lift_tmul,map_one,mul_one]
    exact aeval_X _
  intro c hc x hx
  have hs : algebraMap R F[X] s ≠ 0 := by
    intro hz
    exact hc (by rw [show γ s = 0 from hz,eval_zero])
  refine track_reg ht hc hx (torsion_along F[X] h hs (X_sub_C_ne_zero c) x ?_)
  rw [Algebra.smul_def,delta_X ht]
  exact hx

end
end PhaseTwo.ManuscriptChow
