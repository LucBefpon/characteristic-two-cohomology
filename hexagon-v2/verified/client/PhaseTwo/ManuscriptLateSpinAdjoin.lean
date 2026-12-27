import CharTwo.VertexCoind
import Mathlib.RingTheory.AdjoinRoot

/-! # Corollary 12.4, the quadratic equation for the central coordinate

The coefficient of the central variable identifies this degree-two
extension with its relative dual. Coinduction transports a finite
injective resolution of the base.
-/
namespace PhaseTwo.ManuscriptLate.Spin
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {R S : Type} [CommRing R] [CommRing S]
open Polynomial
open Vertex.Injective
variable (q : R)

abbrev equation := X^2 - C q
abbrev Double := AdjoinRoot (equation q)
abbrev t := AdjoinRoot.root (equation q)
abbrev incl := algebraMap R (Double q)

theorem t_sq : t q ^ 2 = incl q q := by
  have h := AdjoinRoot.mk_self (f := equation q)
  rw [equation,map_sub,map_pow,AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

theorem monic : (equation q).Monic := monic_X_pow_sub_C _ (by decide)

variable [Nontrivial R]

def basis : Module.Basis (Fin 2) R (Double q) :=
  (AdjoinRoot.powerBasis' (monic q)).basis.reindex (finCongr (natDegree_X_pow_sub_C q))

theorem basis_zero : basis q 0 = 1 := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  exact pow_zero _

theorem basis_one : basis q 1 = t q := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  exact pow_one _

theorem decompose (x : Double q) :
    ∃ a b : R, x = incl q a + incl q b * t q := by
  have h := (basis q).sum_repr x
  rw [Fin.sum_univ_two,basis_zero,basis_one,Algebra.smul_def,Algebra.smul_def,mul_one] at h
  exact ⟨_,_,h.symm⟩

theorem injective : Function.Injective (incl q) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic q)
  rw [equation,degree_X_pow_sub_C (by decide : 0 < 2)]
  exact_mod_cast (by decide : (0 : ℕ) < 2)

theorem coefficient (a b : R) :
    (basis q).coord 1 (incl q a + incl q b * t q) = b := by
  have h : incl q a + incl q b * t q = a • basis q 0 + b • basis q 1 := by
    rw [basis_zero,basis_one,Algebra.smul_def,Algebra.smul_def,mul_one]
  rw [h,map_add,map_smul,map_smul]
  simp [Module.Basis.coord_apply]

omit [Nontrivial R] in
theorem swap (a b : R) :
    t q * (incl q a + incl q b * t q) = incl q (b*q) + incl q a * t q := by
  rw [map_mul,← t_sq]
  ring

theorem perfect :
    Function.Bijective (Coind.adjoint (A := Double q) ((basis q).coord 1)) := by
  constructor
  · intro x y h
    obtain ⟨a,b,rfl⟩ := decompose q x
    obtain ⟨c,d,rfl⟩ := decompose q y
    have hi := DFunLike.congr_fun (congrArg Coind.lin h) (1 : Double q)
    have hj := DFunLike.congr_fun (congrArg Coind.lin h) (t q)
    change (basis q).coord 1 (1 * _) = (basis q).coord 1 (1 * _) at hi
    change (basis q).coord 1 (t q * _) = (basis q).coord 1 (t q * _) at hj
    rw [one_mul,one_mul,coefficient,coefficient] at hi
    rw [swap,swap,coefficient,coefficient] at hj
    rw [hi,hj]
  intro f
  refine ⟨incl q (f (t q)) + incl q (f 1) * t q,?_⟩
  apply (basis q).ext (f₂ := f.lin)
  intro i
  fin_cases i
  · rw [show (⟨0,_⟩ : Fin 2) = 0 from rfl,basis_zero]
    change (basis q).coord 1 (1 * _) = f 1
    rw [one_mul,coefficient]
  rw [show (⟨1,_⟩ : Fin 2) = 1 from rfl,basis_one]
  change (basis q).coord 1 (t q * _) = f (t q)
  rw [swap,coefficient]

theorem gorenstein (hg : Gorenstein R) : Gorenstein (Double q) := by
  obtain ⟨hn,n,h⟩ := hg
  exact ⟨inferInstance,n,Vertex.Injective.equiv
    (LinearEquiv.ofBijective _ (perfect q)) (Coind.bound (basis q) h)⟩

end
end PhaseTwo.ManuscriptLate.Spin
