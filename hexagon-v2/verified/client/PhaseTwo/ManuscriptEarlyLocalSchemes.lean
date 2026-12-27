import PhaseTwo.ManuscriptEarlyLocalScaled

/-! # The full zero-scheme and reduced maps -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

variable (D : Differential K A)

/-- The affine zero scheme before reduction. -/
abbrev ZeroRing := A ⧸ D.equations

def proj : A →ₐ[K] ZeroRing D := Ideal.Quotient.mkₐ K _

theorem proj_surj : Function.Surjective (proj D) := Ideal.Quotient.mkₐ_surjective _ _

theorem proj_ker (x : A) : proj D x = 0 ↔ x ∈ D.equations :=
  Ideal.Quotient.eq_zero_iff_mem

theorem proj_d (x : A) : proj D (D.d x) = 0 :=
  (proj_ker D _).mpr (Ideal.subset_span ⟨x,rfl⟩)

theorem kill_equations {f : A →ₐ[K] B} (hf : ∀ x, f (D.d x) = 0) :
    D.equations ≤ RingHom.ker f := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact hf x

def zeroAt (x : A →ₐ[K] K) (hx : ∀ a, x (D.d a) = 0) : ZeroRing D →ₐ[K] K :=
  Ideal.Quotient.liftₐ D.equations x (fun _ h => kill_equations D hx h)

def reduction : ZeroRing D →ₐ[K] D.Cone :=
  Ideal.Quotient.liftₐ D.equations D.restrict (fun _ h =>
    D.restrict_eq_zero.mpr (Ideal.le_radical h))

theorem reduction_surj : Function.Surjective (reduction D) := by
  intro a
  obtain ⟨x,rfl⟩ := D.restrict_surjective a
  exact ⟨proj D x,rfl⟩

theorem reduction_ker {z : ZeroRing D} : reduction D z = 0 ↔ IsNilpotent z := by
  obtain ⟨x,rfl⟩ := proj_surj D z
  change D.restrict x = 0 ↔ _
  rw [D.restrict_eq_zero]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,by rw [← map_pow,proj_ker]; exact hm⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,(proj_ker D _).mp ((map_pow _ x m).trans hm)⟩

def coneAt (x : A →ₐ[K] K) (hx : ∀ a, x (D.d a) = 0) : D.Cone →ₐ[K] K :=
  Ideal.Quotient.liftₐ D.equations.radical x (by
    rintro a ⟨m,hm⟩
    exact isNilpotent_iff_eq_zero.mp ⟨m,by rw [← map_pow]; exact kill_equations D hx hm⟩)

namespace Scaled

variable {D : Differential K A} {E : Differential K B} (s : Scaled D E)

theorem into_zero (a : A) : proj E (s.f (D.d a)) = 0 := by
  rw [s.chain,map_mul,proj_d,mul_zero]

def onZero : ZeroRing D →ₐ[K] ZeroRing E :=
  Ideal.Quotient.liftₐ D.equations ((proj E).comp s.f)
    (fun _ h => kill_equations D (f := (proj E).comp s.f) s.into_zero h)

def onCone : D.Cone →ₐ[K] E.Cone :=
  Ideal.Quotient.liftₐ D.equations.radical (E.restrict.comp s.f) (by
    rintro a ⟨m,hm⟩
    exact E.restrict_eq_zero.mpr ⟨m,by
      rw [← map_pow]
      exact (proj_ker E _).mp (kill_equations D (f := (proj E).comp s.f) s.into_zero hm)⟩)

theorem reduction_map : (reduction E).comp s.onZero = s.onCone.comp (reduction D) := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := proj_surj D a
  rfl

theorem evaluation : E.eval.comp s.onH = s.onCone.comp D.eval := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := D.cls_surjective a
  rfl

end Scaled

end
end PhaseTwo.Manuscript.Local
