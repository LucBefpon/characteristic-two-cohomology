import PhaseTwo.ChartAway
import CharTwo.ExampleGL2Coordinates
import CharTwo.VertexMatrixCone

/-! # The matrix group GLₙ and its principal open coordinate ring -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

abbrev Mat (n : ℕ) (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin n) R
abbrev Poly (K : Type) [Field K] (n : ℕ) := MatPoly (Fin n) K

/-- The matrix functor on all commutative K-algebras. -/
def functor : GroupFunctor K where
  obj R _ _ := Mat n R
  group _ _ _ := inferInstance
  map u := Matrix.GeneralLinearGroup.map u.toRingHom
  id _ _ _ _ := Units.ext (Matrix.ext fun _ _ => rfl)
  comp _ _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

abbrev det : Poly K n := (variableMatrix (Fin n) K).det
abbrev Coord := Localization.Away (det K n)

instance finiteType : Algebra.FiniteType K (Coord K n) := loc_type K _

theorem eval_det (Y : Matrix (Fin n) (Fin n) R) :
    evalMatrix Y (det K n) = Y.det := by
  exact ((evalMatrix (K := K) Y).toRingHom.map_det (variableMatrix (Fin n) K)).trans
    (congrArg Matrix.det (variableMatrix_eval Y))

theorem det_ne : det K n ≠ 0 := by
  intro h
  have he := eval_det K n (1 : Matrix (Fin n) (Fin n) K)
  rw [h,map_zero,Matrix.det_one] at he
  exact zero_ne_one he

instance domain : IsDomain (Coord K n) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (det K n)) _ (by
    rintro _ ⟨i,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i (det_ne K n)))

def entry (i j : Fin n) : Coord K n := loc K (det K n) (X (i,j))

def generic : Mat n (Coord K n) :=
  Matrix.nonsingInvUnit ((variableMatrix (Fin n) K).map (loc K (det K n))) (by
    have h := (loc K (det K n)).toRingHom.map_det (variableMatrix (Fin n) K)
    exact h ▸ loc_unit K (det K n))

theorem generic_entry (i j : Fin n) : (generic K n).val i j = entry K n i j := rfl

def evaluate (x : Mat n R) : Coord K n →ₐ[K] R :=
  awayLiftAlgHom (evalMatrix (K := K) x.val) (s := det K n) (by
    rw [eval_det]
    exact (Matrix.GeneralLinearGroup.det x).isUnit)

theorem eval_entry (x : Mat n R) (i j : Fin n) :
    evaluate K n x (entry K n i j) = x.val i j := by
  unfold evaluate entry
  exact (awayLiftAlgHom_algebraMap _ _ _).trans (evalMatrix_X _ _ _)

theorem hom_ext {p q : Coord K n →ₐ[K] R}
    (he : ∀ i j, p (entry K n i j) = q (entry K n i j)) : p = q := by
  apply loc_ext
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  exact he i j

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K n →ₐ[K] R) ≃ Mat n R where
  toFun p := Matrix.GeneralLinearGroup.map p.toRingHom (generic K n)
  invFun := evaluate K n
  left_inv p := by
    apply hom_ext K n
    intro i j
    rw [eval_entry]
    rfl
  right_inv x := Units.ext (Matrix.ext fun i j => eval_entry K n x i j)

def coordinates : (functor K n).Coordinates (Coord K n) where
  chart := chart K n
  natural _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

abbrev group := (coordinates K n).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K n).Point R ≃* Mat n R :=
  (coordinates K n).points R

theorem points_entry (x : (group K n).Point R) (i j : Fin n) :
    (points K n R x).val i j = x.eval (entry K n i j) := rfl

theorem points_natural (p : R →ₐ[K] S) (x : (group K n).Point R) :
    points K n S (Point.extend p x) = Matrix.GeneralLinearGroup.map p.toRingHom (points K n R x) :=
  (coordinates K n).points_natural p x

theorem counit_entry (i j : Fin n) :
    (group K n).ε (entry K n i j) = (1 : Matrix (Fin n) (Fin n) K) i j :=
  eval_entry K n (1 : Mat n K) i j

end
end PhaseTwo.ManuscriptLinearGroup
