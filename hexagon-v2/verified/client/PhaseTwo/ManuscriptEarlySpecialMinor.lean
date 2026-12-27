import PhaseTwo.ManuscriptEarlySpecialCorner
import PhaseTwo.ManuscriptEarlySpecialEntries

/-! # The nonzero quadratic minor and its two torus weights -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

namespace Corner
variable (K) [CharP K 2] (c : Corner n)

def minor : N K n := z K n c.i c.a * z K n c.j c.b + z K n c.i c.b * z K n c.j c.a

def fromLeft : N K n := z K n c.i c.a * z K n c.j c.a
def fromRight : N K n := z K n c.i c.b * z K n c.j c.b

/-- In diagonal coordinates, ω₂ + ω_{m−2}. -/
def weight : Lattice n := (letter c.a + letter c.b) - (letter c.i + letter c.j)

def simple : Lattice n := letter c.a - letter c.b

theorem minor_degree : c.minor K ∈ (group K n).coneDegree 2 :=
  Submodule.add_mem _ (Ground.degree_mul (z_degree K n _ _) (z_degree K n _ _))
    (Ground.degree_mul (z_degree K n _ _) (z_degree K n _ _))

theorem left_degree : c.fromLeft K ∈ (group K n).coneDegree 2 :=
  Ground.degree_mul (z_degree K n _ _) (z_degree K n _ _)

theorem right_degree : c.fromRight K ∈ (group K n).coneDegree 2 :=
  Ground.degree_mul (z_degree K n _ _) (z_degree K n _ _)

theorem minor_ne : c.minor K ≠ 0 := by
  intro h
  have he := congrArg (coneEval (nullVector (c.witness_square K))
    (nullVector_square (c.witness_square K))) h
  rw [minor,map_add,map_mul,map_mul,z_null,z_null,z_null,z_null,map_zero] at he
  simp [witness,c.ab.ne,c.ab.ne',c.ij.ne,c.ij.ne'] at he

variable [IsAlgClosed K] [NeZero n]

theorem minor_torus (t : TorusPoints K n) :
    (onN K n).act ((flag K n).T.τ t) (c.minor K) =
      (character c.weight t : K) • c.minor K := by
  rw [minor,map_add,map_mul,map_mul,z_torus,z_torus,z_torus,z_torus,smul_add]
  congr 1
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Units.val_mul,← character_add,
      show letter c.a - letter c.i + (letter c.b - letter c.j) = c.weight by unfold weight;abel]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Units.val_mul,← character_add,
    show letter c.b - letter c.i + (letter c.a - letter c.j) = c.weight by unfold weight;abel]

theorem left_torus (t : TorusPoints K n) :
    (onN K n).act ((flag K n).T.τ t) (c.fromLeft K) =
      (character (c.weight + c.simple) t : K) • c.fromLeft K := by
  rw [fromLeft,map_mul,z_torus,z_torus,smul_mul_assoc,mul_smul_comm,smul_smul,
    ← Units.val_mul,← character_add,show letter c.a - letter c.i + (letter c.a - letter c.j)
      = c.weight + c.simple by unfold weight simple;abel]

end Corner

end
end PhaseTwo.Manuscript.Special
