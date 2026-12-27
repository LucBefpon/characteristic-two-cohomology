import PhaseTwo.ManuscriptLateSOScheme
import PhaseTwo.ManuscriptLatePfGenerators

/-! # Corollary 12.4, elimination of the trace and of absent variables -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open Pf (Eqn Polys pivot equation retain reducedEqn substitute inject)
open MvPolynomial (X aeval)
variable {a b : Fin n}

def keep (alt : Bool) : SpVar n → Prop
  | .vec _ => alt = false
  | .mat .. => True

def active (alt : Bool) : Eqn n → Prop
  | .vec _ => alt = false
  | _ => True

def retained (alt : Bool) (b : Fin n) (q : Eqn n) : Prop := Pf.rest b q ∧ active alt q

abbrev Var (alt : Bool) (a : Fin n) := {i : Pf.Var a // keep alt i.val}
abbrev Free (K : Type) [Field K] (alt : Bool) (a : Fin n) := MvPolynomial (Var alt a) K

open scoped _root_.Classical

variable (K alt a)
def omitV : Pf.Free K a →ₐ[K] Free K alt a :=
  aeval fun i => if h : keep alt i.val then X ⟨i,h⟩ else 0

def putV : Free K alt a →ₐ[K] Pf.Free K a := aeval fun i => X i.val

def eliminate : Polys K n →ₐ[K] Free K alt a := (omitV K alt a).comp (substitute K a)

def includeVars : Free K alt a →ₐ[K] Polys K n := (inject K a).comp (putV K alt a)

def relation (q : Eqn n) := eliminate K alt a (equation K q)

def relations (F : Eqn n → Prop) : Ideal (Free K alt a) :=
  Ideal.span {x | ∃ q, F q ∧ x = relation K alt a q}

theorem omit_put (z : Free K alt a) : omitV K alt a (putV K alt a z) = z := by
  have h : (omitV K alt a).comp (putV K alt a) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,putV,MvPolynomial.aeval_X,omitV,MvPolynomial.aeval_X,
      dite_eq_left i.property]
    rfl
  exact DFunLike.congr_fun h z

theorem elim_include (z : Free K alt a) : eliminate K alt a (includeVars K alt a z) = z := by
  rw [eliminate,includeVars,AlgHom.comp_apply,AlgHom.comp_apply,Pf.sub_inject,omit_put]

theorem put_omit (i : Pf.Var a) (hi : keep alt i.val) :
    putV K alt a (omitV K alt a (X i)) = X i := by
  rw [omitV,MvPolynomial.aeval_X,dite_eq_left hi,putV,MvPolynomial.aeval_X]

theorem put_elim (i : SpVar n) (hi : keep alt i) :
    putV K alt a (eliminate K alt a (X i)) = substitute K a (X i) := by
  rw [eliminate,AlgHom.comp_apply]
  by_cases h : i ≠ pivot a
  · rw [Pf.sub_kept h,put_omit K alt a _ hi]
  rw [not_ne_iff.mp h,Pf.sub_pivot,map_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  have hk : pivot j ≠ pivot a := mt Pf.pivot_inj.mp (mem_erase.mp hj).1
  rw [Pf.keepVar,dite_eq_left hk,put_omit K alt a _ (show keep alt (pivot j) from trivial)]

theorem elim_vec (i : Letter n) : eliminate K true a (spGenV K n i) = 0 := by
  have h : SpVar.vec i ≠ pivot a := by simp [Pf.pivot]
  rw [eliminate,AlgHom.comp_apply,spGenV,Pf.sub_kept h,omitV,MvPolynomial.aeval_X]
  exact dite_eq_right (show ¬keep true (.vec i) by simp [keep])

variable [CharP K 2]

theorem put_relation {q : Eqn n} (h : active alt q) :
    putV K alt a (relation K alt a q) = reducedEqn K a q := by
  let φ := (putV K alt a).comp (eliminate K alt a)
  have hp : (spGenP K n).map φ = (spGenP K n).map (substitute K a) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,spGenP,Matrix.of_apply]
    split_ifs <;> first | exact put_elim K alt a _ trivial | rw [map_zero,map_zero]
  have he (p : Polys K n →ₐ[K] Pf.Free K a) :
      p (equation K q) =
        Pf.expr ((spGenP K n).map p) (fun i => p (spGenV K n i)) q :=
    Pf.expr_map p.toRingHom (Pf.generic K n) _ _
  change φ (equation K q) = substitute K a (equation K q)
  rw [he,he,hp]
  cases q with
  | mat _ _ _ | coeff _ _ _ => rfl
  | vec i =>
    have hv : (fun i => φ (spGenV K n i)) = fun i => substitute K a (spGenV K n i) :=
      funext fun j => put_elim K alt a (.vec j) h
    rw [hv]

theorem inactive_eq {q : Eqn n} (h : ¬active alt q) : relation K alt a q = 0 := by
  cases q with
  | mat _ _ _ | coeff _ _ _ => exact False.elim (h trivial)
  | vec i =>
    have ht : alt = true := Bool.eq_true_of_not_eq_false h
    subst alt
    have he := Pf.expr_map (eliminate K true a).toRingHom (Pf.generic K n) (spGenV K n) (.vec i)
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,elim_vec] at he
    exact he.trans (by rw [Pf.expr,show (fun _ : Letter n => (0 : Free K true a)) = 0 from rfl,
      Matrix.mulVec_zero,Pi.zero_apply])

end
end PhaseTwo.ManuscriptLate.SO
