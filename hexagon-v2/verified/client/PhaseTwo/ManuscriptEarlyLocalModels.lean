import PhaseTwo.ManuscriptEarlyLocalAxis
import PhaseTwo.ManuscriptEarlyLocalSchemes

/-! # The zero schemes and reduced cones of the stabilized complex are products -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {I J : Type} [CharP K 2] (D : Differential K (Q J K))

local notation "R" => Q (Slots I J) K
local notation "E" => Polynomial.extension I D
local notation "T" => total I D

theorem projection_rename (a : Q J K) : proj (T) (rename z (D.d a)) = 0 := by
  rw [← dz_poly]
  exact proj_d (T) _

theorem projection_v (i : I) : proj (T) (X (v i)) = 0 := by
  rw [← du D i]
  exact proj_d (T) _

def zeroAxis : ZeroRing (T) →ₐ[K] MvPolynomial I (ZeroRing D) :=
  Ideal.Quotient.liftₐ _ (axis I (proj D))
    (fun _ h => kill_equations (T) (axis_d D (proj D) (proj_d D)) h)

def zeroIn : ZeroRing D →ₐ[K] ZeroRing (T) :=
  Ideal.Quotient.liftₐ _ ((proj (T)).comp (rename z))
    (fun _ h => kill_equations D (f := (proj (T)).comp (rename z)) (projection_rename D) h)

def zeroModel : ZeroRing (T) ≃ₐ[K] MvPolynomial I (ZeroRing D) :=
  AlgEquiv.ofBijective (zeroAxis D)
    (axis_bijective (proj D) (proj (T)) (proj_surj D) (proj_surj (T))
      (zeroAxis D) (zeroIn D) (fun _ => rfl) (fun _ => rfl) (projection_v D))

theorem zeroModel_proj (p : R) : zeroModel D (proj (T) p) = axis I (proj D) p := rfl

private theorem reduced_poly [IsReduced A] : IsReduced (MvPolynomial I A) := by
  constructor
  intro p hp
  apply MvPolynomial.ext
  intro d
  change p.coeff d = 0
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro P hP
  let : P.IsPrime := hP
  have hz := (hp.map (MvPolynomial.map (Ideal.Quotient.mk P))).eq_zero
  have he := congrArg (fun q : MvPolynomial I (A ⧸ P) => q.coeff d) hz
  rw [MvPolynomial.coeff_map] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

def coneAxis : (T).Cone →ₐ[K] MvPolynomial I D.Cone :=
  Ideal.Quotient.liftₐ _ (axis I D.restrict) (by
    let := D.cone_reduced
    let := reduced_poly (A := D.Cone) (I := I)
    rintro p ⟨m,hm⟩
    apply isNilpotent_iff_eq_zero.mp
    exact ⟨m,by
      rw [← map_pow]
      exact kill_equations (T) (axis_d D D.restrict D.restrict_boundary) hm⟩)

def coneIn : D.Cone →ₐ[K] (T).Cone :=
  Ideal.Quotient.liftₐ _ ((T).restrict.comp (rename z)) (by
    rintro p ⟨m,hm⟩
    apply (T).restrict_eq_zero.mpr
    refine ⟨m,?_⟩
    rw [← map_pow]
    exact (proj_ker (T) _).mp
      (kill_equations D (f := (proj (T)).comp (rename z)) (projection_rename D) hm))

def coneModel : (T).Cone ≃ₐ[K] MvPolynomial I D.Cone :=
  AlgEquiv.ofBijective (coneAxis D)
    (axis_bijective D.restrict (T).restrict D.restrict_surjective (T).restrict_surjective
      (coneAxis D) (coneIn D) (fun _ => rfl) (fun _ => rfl)
      (fun i => (T).restrict_eq_zero.mpr (Ideal.le_radical
        ((proj_ker (T) _).mp (projection_v D i)))))

theorem coneModel_restrict (p : R) :
    coneModel D ((T).restrict p) = axis I D.restrict p := rfl

end Stabilization

end
end PhaseTwo.Manuscript.Local
