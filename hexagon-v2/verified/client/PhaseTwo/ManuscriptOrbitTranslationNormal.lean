import PhaseTwo.ManuscriptOrbitTranslationAverage

/-!
# Averaging on the normalized orbit

A square of any nonzero denominator from the original orbit is fixed
by the whole preimage. Clear that square to extend both averaging
identities from ambient coordinates to the normalization.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] {j : D.Hom Y}
    {red : Y.Reductive} {y : Null Y} {a : A}

def fromOrbit (red : Y.Reductive) (y : Null Y) : A →ₐ[K] A :=
  (groupPull red y).comp (Inversion.restrict Y.σ)

theorem fromOrbit_eval (red : Y.Reductive) (y : Null Y) (g : Y.Point R) (b : A) :
    g.eval (fromOrbit red y b) = (conjugated (expPoint red y).val g).eval b :=
  DFunLike.congr_fun (involution_orbit_test _ (expPoint red y).property red.smooth g) b

theorem fromOrbit_mem (red : Y.Reductive) (y : Null Y) (b : A) :
    fromOrbit red y b ∈ orbit_normal red y :=
  image_mem red y _

theorem clear_square (ha : a ∈ orbit_normal red y) :
    ∃ b c : A, (fromOrbit red y c)^2 ≠ 0 ∧ a * (fromOrbit red y c)^2 = fromOrbit red y b := by
  let := red.domain
  obtain ⟨b,c,hc,he⟩ := (fractions red y a).mp ha
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective Y.σ b
  obtain ⟨c,rfl⟩ := Inversion.restrict_surjective Y.σ c
  change a * fromOrbit red y c = fromOrbit red y b at he
  exact ⟨b*c,c,pow_ne_zero 2 hc,by rw [sq,← mul_assoc,he,map_mul]⟩

variable (h : Central j (expPoint red y).val) (m : Average D (shift j (expPoint red y).val))
include h

theorem Central.project_eval (μ : B →ₗ[K] K) (g : Y.Point R) (b : A) :
    g.eval (project j μ (fromOrbit red y b)) =
      slice μ ((Point.extend (leftPoint D R).eval (shift j (expPoint red y).val) *
        rightPoint B (conjugated (expPoint red y).val g)).eval b) := by
  rw [Translation.project_eval,fromOrbit_eval,h.translate,rightPoint,← conjugated_extend]
  rfl

include m

theorem Central.fixed_square (c : A) : Fixed j ((fromOrbit red y c)^2) := by
  intro R _ _ g d
  rw [map_pow,map_pow,fromOrbit_eval,fromOrbit_eval,h.translate,m.orbit_square h.multiplicative]

theorem Central.fixed_image (b : A) : Fixed j (project j m.μ (fromOrbit red y b)) := by
  intro R _ _ g d
  rw [h.project_eval,h.project_eval,← m.shifted d (conjugated (expPoint red y).val g),
    h.multiplicative,h.translate]
  simp only [rightPoint,map_mul,mul_assoc]
  rfl

theorem Central.identity_image (b : A) :
    project j (against m.μ ((shift j (expPoint red y).val).eval m.norm)) (fromOrbit red y b) =
      fromOrbit red y b := by
  change Y.generic.eval (project j _ (fromOrbit red y b)) = Y.generic.eval (fromOrbit red y b)
  rw [h.project_eval,m.norm_identity h.multiplicative,fromOrbit_eval]

theorem Central.fixed (ha : a ∈ orbit_normal red y) : Fixed j (project j m.μ a) := by
  let := red.domain
  obtain ⟨b,c,hc,he⟩ := clear_square ha
  apply fixed_cancel hc (h.fixed_square m c)
  rw [← project_mul _ _ _ (h.fixed_square m c),he]
  exact h.fixed_image m b

theorem Central.identity (ha : a ∈ orbit_normal red y) :
    project j (against m.μ ((shift j (expPoint red y).val).eval m.norm)) a = a := by
  let := red.domain
  obtain ⟨b,c,hc,he⟩ := clear_square ha
  apply mul_right_cancel₀ hc
  rw [← project_mul _ _ _ (h.fixed_square m c),he,h.identity_image m]

end PhaseTwo.ManuscriptOrbit.Translation
