import PhaseTwo.ManuscriptVolumePair

/-!
# Gluing the coefficient functionals of Jacobian frames
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {R : Type} [CommRing R] [Algebra R E] [Fintype ι]
    {J : (ι → R) → R} {x y : ι → R}

/-- A Jacobian on integral tuples, with dual partials in the function field. -/
structure Frames (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra R E]
    (J : (ι → R) → R) where
  size : finrank K E = 2 ^ Fintype.card ι
  deriv : (ι → R) → ι → E →ₗ[K] E
  chart : ∀ x, J x ≠ 0 → Dual (algebraMap R E ∘ x) (deriv x)
  change : ∀ x, J x ≠ 0 → ∀ i r,
    algebraMap R E (J (Function.update x i r)) = algebraMap R E (J x) * deriv x i (algebraMap R E r)

namespace Frames
variable (f : Frames K E J)

def localTrace (x : ι → R) : E →ₗ[K] E :=
  (top (f.deriv x)).comp (LinearMap.mul K E (algebraMap R E (J x)))

theorem at_frame (x : ι → R) (z : E) :
    f.localTrace x z = top (f.deriv x) (algebraMap R E (J x) * z) := rfl

theorem same {k : Type} [Field k] [Infinite k] [Algebra k R] (hm : AffineIn k J)
    (hx : J x ≠ 0) (hy : J y ≠ 0) : f.localTrace x = f.localTrace y := by
  refine connected hm f.localTrace ?_ _ _ hx hy
  intro s t hs ht i hi
  have he : t = Function.update s i (t i) := by
    funext j
    by_cases hji : j = i
    · simp [hji]
    rw [Function.update_of_ne hji,hi _ hji]
  have hh := f.change s hs i (t i)
  rw [←he] at hh
  apply LinearMap.ext
  intro z
  rw [at_frame,at_frame,hh,mul_assoc,mul_left_comm (algebraMap R E (J s))]
  exact ((f.chart s hs).replace (f.chart t ht) f.size (i := i) (fun j hj =>
    congrArg (algebraMap R E) (hi j hj)) _).symm

theorem constant (hx : J x ≠ 0) (z : E) :
    f.localTrace x z ∈ Set.range (algebraMap K E) :=
  (f.chart x hx).scalar f.size _

theorem nontrivial [IsFractionRing R E] (hx : J x ≠ 0) :
    ∃ z, f.localTrace x z = 1 := by
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hx
  refine ⟨mono (algebraMap R E ∘ x) Finset.univ / algebraMap R E (J x),?_⟩
  rw [at_frame,mul_div_cancel₀ _ hn,(f.chart x hx).top_mono,ite_eq_left rfl]

end Frames

end
end PhaseTwo.ManuscriptVolume
