import PhaseTwo.ManuscriptEarlyLocalOrder
import PhaseTwo.RepJetReduced

/-! # Scaled pullbacks on the original products in Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- A polynomial map after clearing denominators by a square. -/
structure Scaled (D : Differential K A) (E : Differential K B) where
  f : A →ₐ[K] B
  u : B
  regular : ∀ b, u * b = 0 → b = 0
  cycle : E.d u = 0
  chain : ∀ a, f (D.d a) = u * E.d (f a)

namespace Scaled

variable {D : Differential K A} {E : Differential K B} (s : Scaled D E)

def onCycles : D.cycles →ₐ[K] E.cycles :=
  (s.f.comp D.cycles.val).codRestrict E.cycles fun z => by
    change E.d (s.f z.val) = 0
    apply s.regular
    rw [← s.chain,D.d_cycle,map_zero]

theorem primitive (a : A) : E.d (s.u * s.f a) = s.f (D.d a) := by
  rw [E.product,s.cycle,mul_zero,add_zero,s.chain]

def onH : D.H →ₐ[K] E.H :=
  Ideal.Quotient.liftₐ D.boundaries (E.cls.comp s.onCycles) <| by
    rintro z ⟨x,hx⟩
    apply E.cls_eq_zero_iff.mpr
    exact ⟨_,(s.primitive x).trans (congrArg s.f hx)⟩

theorem onH_cls (z : D.cycles) : s.onH (D.cls z) = E.cls (s.onCycles z) := rfl

variable (y : B →ₐ[K] K) (hy : ∀ b, y (E.d b) = 0)

include hy in
theorem point (a : A) : (y.comp s.f) (D.d a) = 0 := by
  rw [AlgHom.comp_apply,s.chain,map_mul,hy,mul_zero]

theorem onH_point :
    (E.descend y hy).comp s.onH = D.descend (y.comp s.f) (s.point y hy) := by
  apply AlgHom.ext
  intro a
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  rfl

theorem approximate_mul (hf : JetAt s.f y) (hu : y s.u ≠ 0) (r : ℕ) (b : B) :
    ∃ a, s.u * s.f a - b ∈ (RingHom.ker y)^r := by
  have h : IsUnit (jet y r s.u) := PhaseTwo.Rep.unit_from_residue
    (residue_nil y r) (show residue y r (jet y r s.u) ≠ 0 from hu)
  obtain ⟨d,hd⟩ := h.exists_right_inv
  obtain ⟨c,hc⟩ := jet_surj y r (d * jet y r b)
  obtain ⟨a,ha⟩ := hf.approximate r c
  refine ⟨a,Ideal.pow_le_pow_right (Nat.le_succ _) ((jet_eq _ _ _ _).mp ?_)⟩
  rw [map_mul,(jet_eq _ _ _ _).mpr ha,hc,← mul_assoc,hd,one_mul]

end Scaled

end
end PhaseTwo.Manuscript.Local
