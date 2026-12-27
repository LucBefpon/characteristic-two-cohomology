import PhaseTwo.ManuscriptEarlyProjectiveScheme
import PhaseTwo.ManuscriptEarlyProjectiveKernel
import PhaseTwo.ManuscriptEarlyProjectiveLocal

/-! # The Zariski quotient of GL₄ by scalar matrices -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

variable (K) [Algebra K R] [Algebra K S]

def fromGL (R : Type) [CommRing R] [Algebra K R] : GL4 R →* (group K).Point R :=
  (points K R).symm.toMonoidHom.comp project

theorem fromGL_apply (g : GL4 R) (i j k l : I) :
    (fromGL K R g).eval (entry K i j k l) = g.val i j * (g⁻¹).val k l :=
  points_symm_eval K (project g) i j k l

theorem fromGL_natural (f : R →ₐ[K] S) (g : GL4 R) :
    Point.extend f (fromGL K R g) =
      fromGL K S (Matrix.GeneralLinearGroup.map f.toRingHom g) := by
  apply Point.ext
  apply hom_ext
  intro i j k l
  rw [Point.extend_eval,fromGL_apply,fromGL_apply,map_mul,← map_inv]
  rfl

theorem fromGL_fibers (g h : GL4 R) :
    fromGL K R g = fromGL K R h ↔ ∃ c : Rˣ, g.val = c.val • h.val := by
  rw [← fibers]
  exact (points K R).symm.injective.eq_iff

/-- Every point lifts after restriction to a principal open cover. The
four functions sum to one, and a lift is available on every base change
inverting any one of them. -/
theorem locally_surjective (z : (group K).Point R) :
    ∃ a : I → R, (∑ i, a i) = 1 ∧ ∀ i, ∀ (S : Type) [CommRing S] [Algebra K S],
      ∀ f : R →ₐ[K] S, IsUnit (f (a i)) → ∃ g : GL4 S, fromGL K S g = Point.extend f z := by
  let p := points K R z
  refine ⟨patch p,cover p,?_⟩
  intro i S _ _ f h
  obtain ⟨g,hg⟩ := lift_after p i f.toRingHom h
  refine ⟨g,?_⟩
  change (points K S).symm (project g) = _
  rw [hg]
  apply Point.ext
  apply hom_ext
  intro j k l m
  rw [points_symm_eval]
  rfl

end
end PhaseTwo.Manuscript.Projective
