import PhaseTwo.ConeLine

/-!
# Passage to products with affine space
-/
namespace PhaseTwo.Cone
noncomputable section
open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}
open Polynomial

variable {u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)}
variable [CharP K 2]

theorem square_poly {g : R →ₐ[K] B} (hg : ∀ r, g r = 0 → r^2 = 0)
    (p : R[X]) (h : p.map g.toRingHom = 0) : p ^ 2 = 0 := by
  have h₂ : (2 : R[X]) = 0 := by
    have hK : (2 : K) = 0 := by simp
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap K R[X]) hK
  have hs (s : Finset ℕ) : (∑ i ∈ s, Polynomial.C (p.coeff i) * X ^ i)^2 = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have he : g (p.coeff i) = 0 := by
        have ht := congrArg (fun q : B[X] => q.coeff i) h
        simp only [coeff_map,coeff_zero] at ht
        exact ht
      rw [Finset.sum_insert hi,_root_.add_sq,h₂,zero_mul,zero_mul,add_zero,ih,add_zero,
        _root_.mul_pow,← _root_.map_pow,hg _ he,_root_.map_zero,zero_mul]
  exact (congrArg (· ^ 2) p.as_sum_range_C_mul_X_pow).trans (hs _)

theorem Comparison.extend (h : Comparison u) : Comparison (Cone.extend u) := by
  have := h.reduced
  have : IsReduced (Polynomial (Tangent (RingHom.ker y))) := by
    constructor
    intro p hp
    ext i
    rw [coeff_zero]
    exact IsReduced.eq_zero _ (Polynomial.isNilpotent_iff.mp hp i)
  refine ⟨h.graded.extend,?_,isReduced_of_injective (line_graded y) (line_graded y).injective,?_⟩
  · intro b
    obtain ⟨q,rfl⟩ := lineMap_surjective y b
    obtain ⟨p,rfl⟩ := Polynomial.map_surjective u.toRingHom h.surjective q
    exact ⟨_,extend_map u p⟩
  intro a ha
  obtain ⟨p,rfl⟩ := lineMap_surjective x a
  rw [extend_map] at ha
  have he := lineMap_injective y (ha.trans (map_zero _).symm)
  rw [← _root_.map_pow,square_poly h.kernel p he,map_zero]

theorem Compares.line (h : Compares K (RingHom.ker x) (RingHom.ker y)) :
    Compares K (RingHom.ker (line x)) (RingHom.ker (line y)) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,hu.extend⟩

theorem Compares.affine (h : Compares K (RingHom.ker x) (RingHom.ker y)) (i : ℕ) :
    Compares K (RingHom.ker (origin x i)) (RingHom.ker (origin y i)) := by
  induction i with
  | zero =>
    exact (h.left (equivalent_equiv _ (origin_zero x))).right
      (equivalent_equiv _ (origin_zero y)).symm
  | succ i ih =>
    exact (ih.line.left (equivalent_equiv _ (origin_succ x i))).right
      (equivalent_equiv _ (origin_succ y i)).symm

end
end PhaseTwo.Cone
