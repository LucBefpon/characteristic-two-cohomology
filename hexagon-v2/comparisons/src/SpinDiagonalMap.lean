import SpinRootDerived
import SpinDiagonalWeights

/-!
# A split Clifford torus in the commutator group
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
variable {k l : Fin n}

def diagMap (k : Fin n) (R : Type) [CommRing R] : (Fin n → Rˣ) →* Mat n R where
  toFun t := Matrix.diagonal (fun x => (weight k t x).val)
  map_one' := by simp [weight]
  map_mul' t u := by rw [Matrix.diagonal_mul_diagonal]; simp only [weight_mul,Units.val_mul]

theorem diagMap_eq (k : Fin n) (t : Fin n → Rˣ) :
    diagMap k R t = Matrix.diagonal (fun x => (weight k t x).val) := rfl

theorem diagMap_map (k : Fin n) (t : Fin n → Rˣ) (u : R →+* S) :
    (diagMap k R t).map u = diagMap k S (fun i => Units.map u.toMonoidHom (t i)) := by
  ext x y
  rw [diagMap_eq,diagMap_eq,Matrix.map_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · exact weight_map _ _ _ _
  exact map_zero _

variable [CharP K 2] [IsAlgClosed K] (K alt) (h : k ≠ l)
include h

theorem one_factor [CharP R 2] (i : Fin n) (r : Rˣ) :
    Hit ((linear K n alt).rep R) (_root_.commutator _) (diagMap k R (tuple i r)) := by
  rw [diagMap_eq]
  by_cases e : i = k
  · subst i
    have hu := (diagonal_word alt K h true true r).mul (diagonal_word alt K h true false r)
    rw [Matrix.diagonal_mul_diagonal] at hu
    convert hu using 1
    apply congrArg Matrix.diagonal
    funext x
    rw [unit_weight,ite_eq_left rfl]
    cases hk : x k <;> cases hl : x l <;> simp [hk,hl,factor]
  simp only [unit_weight,ite_eq_right e]
  exact diagonal_word alt K e false true r

theorem torus_word (t : Fin n → Rˣ) :
    Hit ((linear K n alt).rep R) (_root_.commutator _) (diagMap k R t) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have e : ∏ i, tuple i (t i) = t := by funext i; simp [Finset.prod_apply,tuple]
  rw [← e]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,map_one]; exact ⟨1,Subgroup.one_mem _,map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,map_mul]
    exact (one_factor alt K h _ _).mul ih

def torusHom (R : Type) [CommRing R] [Algebra K R] :
    (Fin n → Rˣ) →* (group K n alt).Point R where
  toFun t := (torus_word alt K h t).choose
  map_one' := faithful (by rw [(torus_word alt K h _).choose_spec.2,map_one,map_one])
  map_mul' t u := by
    apply faithful
    rw [map_mul ((linear K n alt).rep R),(torus_word alt K h _).choose_spec.2,(torus_word alt K h _).choose_spec.2,
      (torus_word alt K h _).choose_spec.2,map_mul]

theorem torusHom_diag (t : Fin n → Rˣ) :
    (linear K n alt).rep R (torusHom alt K h R t) = diagMap k R t :=
  (torus_word alt K h t).choose_spec.2

def torus : (group K n alt).SplitMap n where
  hom T _ _ := torusHom alt K h T
  natural := by
    intro T U _ _ _ _ u t
    apply faithful
    rw [(linear K n alt).natural,torusHom_diag,torusHom_diag]
    exact diagMap_map k t u.toRingHom

theorem torus_diag (t : Fin n → Rˣ) :
    (linear K n alt).rep R ((torus alt K h).hom R t) =
      Matrix.diagonal (fun x => (weight k t x).val) := torusHom_diag alt K h t

#print axioms torus
#print axioms torus_word

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
