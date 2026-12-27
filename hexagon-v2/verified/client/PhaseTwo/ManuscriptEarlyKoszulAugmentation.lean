import PhaseTwo.ManuscriptEarlyKoszulResolution

/-! # The augmentation and its kernel in a connected grading -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

open CharTwo.Vertex.Free

variable [Algebra K B] (L : Grading (algebraMap K B) H)

theorem proj_zero_mul (x y : B) :
    L.proj 0 (x*y) = L.proj 0 x * L.proj 0 y := by
  obtain ⟨s,hs⟩ := L.decompose x
  rw [← hs,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [L.times (L.homogeneous _ _),L.on_pure (L.homogeneous _ _)]
  rcases lt_trichotomy p 0 with h|h|h
  · rw [L.positive h (L.homogeneous _ _),ite_eq_right h.ne',zero_mul,zero_mul]
  · subst p;rw [ite_eq_left rfl,sub_zero]
  · rw [L.positive (sub_neg.mpr h) (L.homogeneous _ _),ite_eq_right h.ne,mul_zero,zero_mul]

variable [Nontrivial B]

theorem augmentation (hc : Connected K H) :
    ∃ ε : B →ₐ[K] K, ∀ b, algebraMap K B (ε b) = L.proj 0 b := by
  choose e he using fun b => hc _ (L.homogeneous 0 b)
  have hi := (algebraMap K B).injective
  have h (c : K) : e (algebraMap K B c) = c := hi ((he _).trans (L.fixed (L.scalar _)))
  let ε : B →ₐ[K] K := {
    toFun := e
    map_zero' := by simpa only [map_zero] using h 0
    map_one' := by simpa only [map_one] using h 1
    map_add' := fun x y => hi (by rw [he,map_add,map_add,he,he])
    map_mul' := fun x y => hi (by rw [he,proj_zero_mul,map_mul,he,he])
    commutes' := fun c => (h c).trans (Algebra.algebraMap_self_apply _).symm }
  exact ⟨ε,he⟩

/-- Support in internal degrees, computed by any graded resolution of the
field with finite free terms and a single degree-zero generator at the base.
Both existence of the resolution and the support bound are required. -/
def TorBound (K B : Type) [Field K] [CommRing B] [Algebra K B] (H : ℤ → B → Prop)
    (bound : ℕ → ℤ → Prop) : Prop :=
  ∃ (L : Grading (algebraMap K B) H) (ε : B →ₐ[K] K),
    (∀ b, algebraMap K B (ε b) = L.proj 0 b) ∧
    Nonempty (Resolution ε.toRingHom H) ∧
    ∀ P : Resolution ε.toRingHom H, ∀ n p, P.Supported n p → bound n p

end
end PhaseTwo.Manuscript.Koszul
