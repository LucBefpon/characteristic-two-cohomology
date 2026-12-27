import PhaseTwo.ManuscriptEarlyLocalScaled

/-! # The homology spectrum inherits the pointed étale map in Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Scaled
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {D : Differential K A} {E : Differential K B} (s : Scaled D E)
    (y : B →ₐ[K] K) (hy : ∀ b, y (E.d b) = 0) (hf : JetAt s.f y)

include hf hy in
omit [Algebra.FiniteType K B] in
theorem approximate_cycle (r : ℕ) (b : E.cycles) :
    ∃ a : D.cycles, s.f a.val - b.val ∈ (RingHom.ker y)^r := by
  obtain ⟨c,hc⟩ := deep D (RingHom.ker (y.comp s.f))
  obtain ⟨a,ha⟩ := hf.approximate (r+c) b.val
  have he : s.f a - b.val ∈ (RingHom.ker y)^(r+c) :=
    Ideal.pow_le_pow_right (Nat.le_succ _) ha
  have hd : D.d a ∈ (RingHom.ker (y.comp s.f))^(r+c) := by
    rw [← hf.power_iff,s.chain]
    have h := d_pow E y hy _ he
    rw [map_sub,E.d_cycle,sub_zero] at h
    exact Ideal.mul_mem_left _ _ h
  obtain ⟨a',ha',he'⟩ := hc r a hd
  refine ⟨⟨a-a',by rw [Differential.mem_cycles,map_sub,he',sub_self]⟩,?_⟩
  change s.f (a-a') - b.val ∈ _
  rw [map_sub,sub_right_comm]
  exact Submodule.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_add_right _ _) he)
    ((hf.power_iff _ _).mpr ha')

include hf in
theorem approximate_class (n : ℕ) (w : E.H) :
    ∃ a, s.onH a - w ∈ (RingHom.ker (E.descend y hy))^n := by
  obtain ⟨b,rfl⟩ := E.cls_surjective w
  obtain ⟨r,hr⟩ := cycle_order E y hy n
  obtain ⟨a,ha⟩ := s.approximate_cycle y hy hf r b
  refine ⟨D.cls a,?_⟩
  rw [onH_cls,← map_sub]
  exact hr _ ha

include hf in
omit [Algebra.FiniteType K B] in
theorem reflect_class (hu : y s.u ≠ 0) (n : ℕ) :
    ∃ r : ℕ, ∀ a, s.onH a ∈ (RingHom.ker (E.descend y hy))^r →
      a ∈ (RingHom.ker ((E.descend y hy).comp s.onH))^n := by
  rw [onH_point]
  obtain ⟨r,hr⟩ := cycle_order D _ (s.point y hy) n
  refine ⟨r,?_⟩
  intro a ha
  obtain ⟨z,rfl⟩ := D.cls_surjective a
  obtain ⟨w,hw,he⟩ := lift_cycle E y hy r ha
  rw [onH_cls] at he
  obtain ⟨b,hb⟩ := E.cls_eq_iff.mp he.symm
  obtain ⟨c,hc⟩ := s.approximate_mul y hf hu r b
  have hd := d_pow E y hy _ hc
  rw [map_sub,s.primitive,hb] at hd
  change s.f (D.d c) - (s.f z.val - w.val) ∈ _ at hd
  have hm : z.val - D.d c ∈ (RingHom.ker (y.comp s.f))^r := by
    rw [← hf.power_iff,map_sub]
    have heq : s.f z.val - s.f (D.d c) = w.val - (s.f (D.d c) - (s.f z.val - w.val)) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hw hd
  have hv := hr (z - ⟨D.d c,D.sq c⟩) hm
  rwa [map_sub,D.exact_zero,sub_zero] at hv

theorem homology_jet (hf : JetAt s.f y) (hu : y s.u ≠ 0) :
    JetAt s.onH (E.descend y hy) :=
  jet_of_adic (s.approximate_class y hy hf) (s.reflect_class y hy hf hu)

end Scaled

end
end PhaseTwo.Manuscript.Local
