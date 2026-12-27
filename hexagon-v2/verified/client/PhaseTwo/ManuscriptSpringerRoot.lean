import PhaseTwo.ManuscriptSpringerVelocity

/-!
# Initial term on a root subgroup
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable (q : F.Parameter a)

theorem root_apply [Infinite K] {b : B} (f : B →ₐ[K] K) :
    Point.extend f (Point.extend (Polynomial.aeval b) q.path) = q.u (f b) := by
  rw [← q.path_at (f b)]
  apply Point.ext
  apply AlgHom.ext
  intro c
  rw [specializeAt_eval,Point.extend_eval,Point.extend_eval,
    ← Polynomial.aeval_algHom_apply,Polynomial.coe_aeval_eq_eval]

theorem root_mem (hp : 0 < Lattice.pair a η) (c : K) : q.u c ∈ F.T.rising η := by
  intro z
  obtain ⟨f,hf,he⟩ := q.contracted η hp c z
  exact ⟨f,hf,fun t => by rw [F.T.flow_eq]; exact he t⟩

variable [Infinite K]

theorem root_arc (he : Lattice.pair a η = n) (hn : 0 < n) (c : K) (b : A) :
    (arc (root_mem q (η := η) (by omega) c)).eval b =
      Polynomial.expand K n ((q.path.eval b).comp (Polynomial.C c * X)) := by
  apply poly_units_ext
  intro t
  rw [← specializeAt_eval,at_unit,F.T.flow_eq,q.scales,character_pair,he,zpow_natCast,
    Units.val_pow_eq_pow_val,expand_eq_comp_X_pow,eval_comp,eval_comp,
    eval_mul,eval_C,eval_X,eval_pow,eval_X,← specializeAt_eval,q.path_at,mul_comm c]

theorem root_profile (he : Lattice.pair a η = n) (hn : 0 < n) (c : K) :
    Profile η n (q.u c) (c • PhaseTwo.Manuscript.Forms.Parameter.vector q) := by
  refine ⟨root_mem q (by omega) _,?_,?_⟩
  · intro b i hi hi'
    rw [root_arc q he hn,coeff_expand hn,ite_eq_right (Nat.not_dvd_of_pos_of_lt hi hi')]
  intro b
  rw [root_arc q he hn,coeff_expand hn,ite_eq_left (dvd_refl _),Nat.div_self hn,
    comp_C_mul_X_coeff,pow_one,mul_comm]
  rfl

end
end PhaseTwo.ManuscriptSpringer
