import PhaseTwo.ManuscriptCentralCorrection

/-!
# Lifting the closed subgroup through every square-zero quotient
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

variable {I : Ideal A} {D : A →ₗ[K] A}
    {p : R →ₐ[K] S} {x : A →ₐ[K] R}

theorem Correct.one (h : Correct I 1 D) : D 1 = 0 := by
  have he := h.1 1 1
  rw [one_mul,one_mul] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem zero_on_square (hx : ∀ a ∈ I, p (x a) = 0)
    (hn : ∀ r t, p r = 0 → p t = 0 → r*t = 0) {a : A} (ha : a ∈ I^2) : x a = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun b c hb hc => ?_)
  · rw [map_mul]
    exact hn _ _ (hx b hb) (hx c hc)
  rw [map_add,hb,hc,add_zero]

theorem shrink (h : Correct I 1 D) (hx : ∀ a ∈ I, p (x a) = 0)
    (hn : ∀ r t, p r = 0 → p t = 0 → r*t = 0) :
    ∃ f : A →ₐ[K] R, p.comp f = p.comp x ∧ I ≤ RingHom.ker f.toRingHom := by
  have hm (a b : A) : x (D a) * x (D b) = 0 :=
    hn _ _ (hx _ (h.2.1 a)) (hx _ (h.2.1 b))
  let f : A →ₐ[K] R := {
    toFun a := x a - x (D a)
    map_zero' := by simp
    map_one' := by rw [h.one,map_zero,map_one,sub_zero]
    map_add' a b := by rw [map_add,map_add,map_add,add_sub_add_comm]
    map_mul' a b := by
      rw [h.1,map_add,map_mul,map_mul,map_mul,sub_mul,mul_sub,mul_sub,hm]
      ring
    commutes' c := by
      have hc : D (algebraMap K A c) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one,map_smul,h.one,smul_zero]
      rw [hc,map_zero,sub_zero,x.commutes] }
  refine ⟨f,AlgHom.ext fun a => ?_,fun a ha => ?_⟩
  · change p (x a - x (D a)) = p (x a)
    rw [map_sub,hx _ (h.2.1 a),sub_zero]
  have he := zero_on_square hx hn (h.2.2 a ha)
  rw [one_mul,map_sub,sub_eq_zero] at he
  change x a - x (D a) = 0
  rw [he,sub_self]

theorem smooth [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth)
    (U : G.SubgroupEquations) {u : A} (hu : u ∈ good K U.ideal) (he : G.ε u ≠ 0) :
    U.scheme.Smooth := by
  obtain ⟨D,hD⟩ := global U hu he
  apply U.smooth_of_lifts
  intro R S _ _ _ _ p hp hn z hz
  obtain ⟨x,hx⟩ := s p hp hn z.eval
  have hi : ∀ a ∈ U.ideal, p (x a) = 0 := by
    intro a ha
    rw [← AlgHom.comp_apply,hx]
    exact (U.test _ _).mp hz ha
  obtain ⟨f,hf,h⟩ := shrink hD hi hn
  exact ⟨⟨f⟩,(U.test _ _).mpr h,Point.ext (hf.trans hx)⟩

end
end PhaseTwo.ManuscriptCentral
