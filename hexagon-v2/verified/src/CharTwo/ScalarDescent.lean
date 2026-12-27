import CharTwo.ScalarExtension

/-!
# Coefficients in ideals, subalgebras, and quotients

Membership in an extended ideal is tested coefficient by coefficient.
The same principle recognizes extensions on subalgebras and on
quotients, even when the two algebras use different presentations.
-/
namespace CharTwo.Scalar.Extends
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K L A B C D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
    {i : A →+* B} {j : C →+* D} (h : Extends K L i)
    {I : Ideal A} {J : Ideal B} {x : B} {a : A}

theorem part_mem (u : L →ₗ[K] K) (hx : x ∈ I.map i) : h.part u x ∈ I := by
  change x ∈ Submodule.span B (i '' (I : Set A)) at hx
  suffices ∀ y, h.part u (y*x) ∈ I from by simpa only [one_mul] using this 1
  induction hx using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a,ha,rfl⟩ := ha
    intro y
    rw [h.part_mul]
    exact I.mul_mem_left _ ha
  | zero => intro y; rw [mul_zero,map_zero];exact I.zero_mem
  | add x z _ _ hx hz =>
    intro y
    rw [mul_add,map_add]
    exact I.add_mem (hx y) (hz y)
  | smul c x _ hx =>
    intro y
    rw [smul_eq_mul,← mul_assoc]
    exact hx _

theorem mem_map (x : B) : x ∈ I.map i ↔ ∀ u, h.part u x ∈ I := by
  refine ⟨fun hx u => h.part_mem u hx,fun hx => ?_⟩
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hx _))

include h in
theorem map_mem_iff : i a ∈ I.map i ↔ a ∈ I := by
  refine ⟨fun ha => ?_,Ideal.mem_map_of_mem _⟩
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  simpa only [h.part_apply,hu,one_smul] using h.part_mem u ha

theorem ideal_eq (hi : ∀ a ∈ I, i a ∈ J)
    (hj : ∀ x ∈ J, ∀ u, h.part u x ∈ I) : I.map i = J :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ ha => hi _ ha)
    (fun x hx => (h.mem_map x).mpr (hj x hx))

theorem subalgebra (f : C →ₐ[K] A) (g : D →ₐ[L] B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ c, g (j c) = i (f c))
    (hk : ∀ u d, ∃ c, f c = h.part u (g d)) : Extends K L j := by
  apply recognize
  · intro k
    apply hg
    rw [he,f.commutes,g.commutes,h.scalar]
  · intro d
    obtain ⟨s,hs⟩ := h.expand (g d)
    choose v hv using fun k => hk ((basis K L).coord k) d
    have he' : ∑ k ∈ s, basis K L k • j (v k) = d := by
      apply hg
      rw [map_sum]
      refine Eq.trans ?_ hs
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,he,hv]
    rw [← he']
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  intro s v hz k hk
  have he' := congrArg g hz
  simp only [map_sum,map_smul,he,map_zero] at he'
  exact hf ((h.independent s (fun k => f (v k)) he' hk).trans (map_zero f).symm)

theorem quotient (f : A →ₐ[K] C) (g : B →ₐ[L] D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ a, g (i a) = j (f a))
    (hk : ∀ u x, g x = 0 → f (h.part u x) = 0) : Extends K L j := by
  apply recognize
  · intro k
    rw [← f.commutes,← he,h.scalar,g.commutes]
  · intro d
    obtain ⟨x,rfl⟩ := hg d
    obtain ⟨s,hs⟩ := h.expand x
    rw [← hs,map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul,he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  intro s v hz k hk'
  choose w hw using fun k => hf (v k)
  have he' : g (∑ k ∈ s, basis K L k • i (w k)) = 0 := by
    simp only [map_sum,map_smul,he,hw,hz]
  have hl := hk ((basis K L).coord k) _ he'
  rwa [h.part_sum s w hk',hw] at hl

include h

theorem quotient_eq (f : A →ₐ[K] C) (g : B →ₐ[L] D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ a, g (i a) = j (f a))
    (hk : (RingHom.ker f).map i = RingHom.ker g) : Extends K L j := by
  refine h.quotient f g hf hg he ?_
  intro u x hx
  exact h.part_mem u (I := RingHom.ker f) (by rw [hk];exact hx)

theorem range_descend (k : Extends K L j) (f : A →ₐ[K] C) (g : B →ₐ[L] D)
    (he : ∀ a, g (i a) = j (f a)) {c : C} {x : B} (hx : g x = j c) : ∃ a, f a = c := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  refine ⟨h.part u x,?_⟩
  rw [← h.part_natural k f g he,hx,k.part_apply,hu,one_smul]

end
end CharTwo.Scalar.Extends
