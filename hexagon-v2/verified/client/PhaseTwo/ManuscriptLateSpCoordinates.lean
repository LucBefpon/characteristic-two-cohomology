import PhaseTwo.ManuscriptLateSpMatrix

/-! # Theorem 12.6, affine symplectic groups

The quotient represents matrices preserving the standard form over
arbitrary algebras. No radical is used in the construction.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable (K) (n)
def ideal : Ideal (MatPoly (Letter n) K) :=
  let Y := variableMatrix (Letter n) K
  let J := sympJ (MatPoly (Letter n) K) n
  zeroEntries (Y.transpose * J * Y - J)

abbrev Coord := MatPoly (Letter n) K ⧸ ideal K n
abbrev quotient : MatPoly (Letter n) K →ₐ[K] Coord K n := Ideal.Quotient.mkₐ K (ideal K n)
def entry (i j : Letter n) : Coord K n := quotient K n (MvPolynomial.X (i,j))

theorem finite : Algebra.FiniteType K (Coord K n) :=
  Algebra.FiniteType.of_surjective (quotient K n) (Ideal.Quotient.mkₐ_surjective _ _)

variable {K n} [Algebra K R] [Algebra K S]

theorem test (p : MatPoly (Letter n) K →ₐ[K] R) :
    ideal K n ≤ RingHom.ker p ↔
      (Symplectic.value p).transpose * sympJ R n * Symplectic.value p = sympJ R n := by
  rw [ideal,zeroEntries_iff]
  let Y := variableMatrix (Letter n) K
  let J := sympJ (MatPoly (Letter n) K) n
  change p.toRingHom.mapMatrix (Y.transpose * J * Y - J) = 0 ↔ _
  rw [map_sub,map_mul,map_mul,trans_map,show p.toRingHom.mapMatrix J = sympJ R n from
    transport _ _,sub_eq_zero]
  rfl

variable (K)

def evaluate (x : Mat n R) : Coord K n →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (evalMatrix x.val) (by
    have hp : ideal K n ≤ RingHom.ker (evalMatrix (K := K) x.val) := by
      rw [test,Symplectic.value,variableMatrix_eval]
      exact x.property
    exact fun _ h => hp h)

theorem eval_entry (x : Mat n R) (i j : Letter n) :
    evaluate K x (entry K n i j) = x.val i j := evalMatrix_X (K := K) x.val i j

variable {K}

theorem hom_ext {p q : Coord K n →ₐ[K] R}
    (h : ∀ i j, p (entry K n i j) = q (entry K n i j)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun t => h t.1 t.2)

variable (K n)

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K n →ₐ[K] R) ≃ Mat n R where
  toFun p := ⟨Symplectic.value (p.comp (quotient K n)),(test _).mp (by
    intro a ha
    change p (quotient K n a) = 0
    rw [show quotient K n a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero])⟩
  invFun := evaluate K
  left_inv _ := hom_ext fun i j => eval_entry K _ i j
  right_inv x := Subtype.ext (Matrix.ext fun i j => eval_entry K x i j)

def coordinates : (matrices K n).Coordinates (Coord K n) where
  chart := chart K n
  natural _ _ := rfl

abbrev group := (coordinates K n).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K n).Point R ≃* Mat n R :=
  (coordinates K n).points R

variable {K n}

theorem points_entry (x : (group K n).Point R) (i j : Letter n) :
    (points K n R x).val i j = x.eval (entry K n i j) := rfl

theorem entry_one (i j : Letter n) :
    (group K n).ε (entry K n i j) = (1 : M n K) i j :=
  congrArg (fun x : Mat n K => x.val i j) (map_one (points K n K))

theorem entry_mul (x y : (group K n).Point R) (i j : Letter n) :
    (x*y).eval (entry K n i j) = ∑ k, x.eval (entry K n i k) * y.eval (entry K n k j) := by
  rw [← points_entry,map_mul,Mat.mul,Matrix.mul_apply]
  rfl

end
end PhaseTwo.ManuscriptLate.Sp
