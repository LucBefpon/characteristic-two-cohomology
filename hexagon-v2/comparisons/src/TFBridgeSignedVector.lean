import TFBridgeVector
import TFBridgeNormalizer

/-!
# The signed label on the supplied vector-model flag

Identify the matrix columns of the vector model with the hyperbolic
slots of the Clifford comparison. Compute the Weyl signs on its actual
weight lattice and apply the marked-axis calculation in these coordinates.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open Clifford Orthogonal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
    {F : G.Flag} {d : F.Data}

theorem slot_letter (R : Type) [CommRing R] (i : Fin n) (b : Bool) :
    slot R alt i b = Pi.single (.inl (Sp.place (i,b))) 1 := by cases b <;> rfl

theorem slot_scalar (i : Fin n) (b : Bool) {u v : Rˣ}
    (h : u.val • slot R alt i b = v.val • slot R alt i b) : u = v := by
  apply Units.ext
  have e := congrFun h (.inl (Sp.place (i,b)))
  rw [slot_letter,Pi.smul_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at e
  exact e

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (M : Orthogonal.Vector d n alt)

theorem vector_slot [Algebra K R] (t : Fin F.rank → Rˣ) (i : Fin n) (b : Bool) :
    (toMatrix ((projection M.red M.family).point (F.T.splitMap.hom R t))).mulVec
      (slot R alt i b) = (ringCharacter (M.c.weight (i,b)) t).val • slot R alt i b := by
  have he : toMatrix ((projection M.red M.family).point (F.T.splitMap.hom R t)) =
      M.vectorHom (F.T.splitMap.hom R t) := vector_matrix M (F.T.splitMap.hom R t)
  rw [he,slot_letter,Matrix.mulVec_single_one]
  funext j
  change (F.T.splitMap.hom R t).eval (M.coeff j (.inl (Sp.place (i,b)))) = _
  rcases j with j|j
  · obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    rw [M.coeff_p,M.diagonal,monomial_test]
    by_cases e : (i,b) = a
    · subst a
      rw [ite_eq_left rfl,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      rfl
    rw [ite_eq_right (Ne.symm e),Pi.smul_apply,Pi.single_eq_of_ne,smul_zero]
    exact fun h => e ((Sp.place_bijective n).1 (Sum.inl.inj h).symm)
  rw [M.coeff_w,M.radical_torus,Pi.smul_apply,Pi.single_eq_of_ne,smul_zero]
  exact Sum.inr_ne_inl

theorem vector_ground (t : TorusPoints K F.rank) (i : Fin n) (b : Bool) :
    (toMatrix ((projection M.red M.family).point (F.T.τ t))).mulVec (slot K alt i b) =
      (character (M.c.weight (i,b)) t).val • slot K alt i b := by
  have h := vector_slot M t i b
  rw [F.T.splitMap_ground] at h
  exact h

theorem vector_signs {g : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (h : Swaps r (toMatrix ((projection M.red M.family).point g)))
    (hw : F.Implements g w.toLinearMap) (i : Fin n) :
    w (M.c.u i) = if i.val < r then -M.c.u i else M.c.u i := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have e := signed_slot h hw t i true (vector_ground M t i (turn r i true))
  rw [vector_ground] at e
  have q := slot_scalar i true e
  rw [character_torusAct] at q
  apply ht
  simp only [turn] at q
  split_ifs at * <;> exact q

/-- The given flag works without a separately supplied lattice label. -/
theorem vector_result (hr : 1 ≤ r) (hu : r ≤ n) (he : alt = true → Even r) :
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      Swaps r (toMatrix ((projection M.red M.family).point g)) ∧
      g⁻¹ = g ∧ F.Implements g w.toLinearMap ∧ WeylInvolution d w ∧
      w.toLinearMap ∈ d.reflections ∧
      (∀ i, w (M.c.u i) = if i.val < r then -M.c.u i else M.c.u i) ∧
      RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
        (SchemeKernel.equations (projection M.red M.family)).ideal ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S),
        x ∈ minus (projection M.red M.family) F w S ↔ ∃! u : Sˣ, u^2 = 1 ∧ M.spinAxis u = x := by
  have diag (t) : Diagonal ((projection M.red M.family).point (F.T.τ t)) :=
    fun i b => ⟨_,vector_ground M t i b⟩
  obtain ⟨g,w,h,hi,hw,hd⟩ := normalizer (vectorAxis M) M.red (vector_cover M).isogeny diag hu he
  have signs := vector_signs M h hw
  exact ⟨g,w,h,hi,hw,(hd d).1,(hd d).2,signs,vector_ideal M w hr signs,
    vector_minus M w hr signs⟩

#print axioms vector_slot
#print axioms vector_signs
#print axioms vector_result
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
