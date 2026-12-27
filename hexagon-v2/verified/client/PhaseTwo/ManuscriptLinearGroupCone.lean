import PhaseTwo.ManuscriptLinearGroupNatural
import PhaseTwo.ACPull

/-! # The Lie-side cone and the reduced matrix equations -/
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

variable [CharP K 2]

/-- The reduced vanishing ideal of all square-zero matrices. -/
def vanishing : Ideal (Poly K n) :=
  ⨅ (Y : Matrix (Fin n) (Fin n) K) (_ : Y*Y = 0),
    RingHom.ker (MvPolynomial.aeval (R := K) (fun p : Fin n × Fin n => Y p.1 p.2)).toRingHom

/-- Restriction from matrix polynomials to the Lie-side cone. -/
def restrict : Poly K n →ₐ[K] (group K n).Cone :=
  (natural K n).matrixToCone (basis K n)

theorem restrict_surjective : Function.Surjective (restrict K n) :=
  (group K n).polyD.restrict_surjective.comp ((faithful K n).tangent_surjective (basis K n))

theorem restrict_apply (f : (group K n).Cone →ₐ[K] R) (p : Poly K n) :
    f (restrict K n p) =
      evalMatrix ((natural K n).coneMatrix (basis K n) f) p :=
  DFunLike.congr_fun ((natural K n).matrixToCone_apply (basis K n) f) p

theorem restrict_degree (d : ℕ) (x : (group K n).Cone) :
    x ∈ (group K n).coneDegree d ↔ ∃ p : Poly K n, p.IsHomogeneous d ∧ restrict K n p = x := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [← (faithful K n).tangent_degree (basis K n) d] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨p,(mem_homogeneousSubmodule _ _).mp hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,(mem_homogeneousSubmodule _ _).mpr
    ((natural K n).tangentRestriction_homogeneous (basis K n) hp),rfl⟩

variable [IsAlgClosed K]

theorem restrict_ker : RingHom.ker (restrict K n) = vanishing K n := by
  ext p
  simp only [vanishing,Ideal.mem_iInf,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  constructor
  · intro h Y hy
    obtain ⟨f,hf⟩ := ((faithful K n).cone_image (basis K n) Y).mpr
      ⟨tangent K n Y,by rw [sq,hy]⟩
    change evalMatrix Y p = 0
    rw [← hf,← restrict_apply,h,map_zero]
  intro h
  apply CharTwo.PhaseTwo.AC.cone_ext
  intro x
  rw [map_zero,restrict_apply]
  exact h _ (by rw [← sq]; exact (natural K n).coneMatrix_square (basis K n) _)

end
end PhaseTwo.ManuscriptLinearGroup
