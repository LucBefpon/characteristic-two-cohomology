import PhaseTwo.ManuscriptLateSpBasis
import PhaseTwo.ManuscriptLateSpLieReduced

/-! # Theorem 12.6, interleaving the two halves of the vector representation -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
open Orthogonal
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {M : Model G n} {hn : 0 < n}
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples

def place (a : Slot n) : Letter n := if a.2 then Minors.f a.1 else Minors.e a.1

theorem place_bijective (n : ℕ) : Function.Bijective (place (n := n)) := by
  constructor
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ he
    · have h := congrArg Minors.idx (show Minors.e i = Minors.e j from he)
      rw [Minors.idx_e,Minors.idx_e] at h
      rw [h]
    · exact (Minors.e_ne_f i j he).elim
    · exact (Minors.e_ne_f j i he.symm).elim
    have h := congrArg Minors.idx (show Minors.f i = Minors.f j from he)
    rw [Minors.idx_f,Minors.idx_f] at h
    rw [h]
  intro a
  rcases Minors.letter a with h|h
  · exact ⟨e _,h.symm⟩
  exact ⟨f _,h.symm⟩

def order (n : ℕ) := Equiv.ofBijective _ (place_bijective n)

def column (Y : Sp.M n R) (a : Slot n) : Space n R := fun b => Y (place b) (place a)

theorem column_one (a : Slot n) : column (1 : Sp.M n R) a = vec R a := by
  funext b
  simp only [column,Matrix.one_apply,vec,Pi.single_apply,(place_bijective n).1.eq_iff]

theorem polar_column (Y : Sp.M n R) (a b : Slot n) :
    polar (column Y a) (column Y b) = (Y.transpose * sympJ R n * Y) (place a) (place b) := by
  rw [Minors.form_entry]
  rfl

theorem polar_matrix (Y : Sp.M n R) :
    Y.transpose * sympJ R n * Y = sympJ R n ↔
      ∀ a b, polar (column Y a) (column Y b) = polar (vec R a) (vec R b) := by
  have hv (a b : Slot n) : polar (vec R a) (vec R b) = sympJ R n (place a) (place b) := by
    rw [← column_one,← column_one,polar_column,Matrix.transpose_one,one_mul,mul_one]
  simp only [polar_column,hv]
  constructor
  · intro h a b
    rw [h]
  intro h
  ext i j
  obtain ⟨a,rfl⟩ := (place_bijective n).2 i
  obtain ⟨b,rfl⟩ := (place_bijective n).2 j
  exact h a b

def matrix (M : Model G n) : Sp.M n A :=
  Matrix.of fun i j => M.mat ((order n).symm j) ((order n).symm i)

theorem matrix_entry (M : Model G n) (a b : Slot n) :
    matrix M (place b) (place a) = M.mat a b := by
  change M.mat ((order n).symm (order n a)) ((order n).symm (order n b)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem column_eval (M : Model G n) (g : G.Point K) (a : Slot n) :
    column ((matrix M).map g.eval) a = M.op g (vec K a) := by
  funext b
  rw [column,Matrix.map_apply,matrix_entry,M.matrix]

theorem matrix_form (M : Model G n) (h : G.separating) :
    (matrix M).transpose * sympJ A n * matrix M = sympJ A n := by
  ext i j
  apply h
  intro g
  let u : Sp.M n A →+* Sp.M n K := g.eval.toRingHom.mapMatrix
  have hu : u (sympJ A n) = sympJ K n := transport _ _
  have ht : u (matrix M).transpose = (u (matrix M)).transpose := rfl
  change u ((matrix M).transpose * sympJ A n * matrix M) i j = u (sympJ A n) i j
  rw [map_mul,map_mul,ht,hu]
  have hp : (u (matrix M)).transpose * sympJ K n * u (matrix M) = sympJ K n := by
    apply (polar_matrix ((matrix M).map g.eval)).mpr
    intro a b
    rw [column_eval,column_eval,M.symplectic]
  rw [hp]
end
end PhaseTwo.ManuscriptLate.Sp
