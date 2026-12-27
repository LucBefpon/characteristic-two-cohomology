import PhaseTwo.EtaleNeighborhoodPrime

/-! # An explicit principal target open filled by points from the chart -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


/-- Through a single point satisfying the lifting test the image contains a
neighbourhood, even when neither algebra is a domain. -/
theorem open_image [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (h : JetAt f u) :
    ∃ a : R, u (f a) ≠ 0 ∧ ∀ x : R →ₐ[K] K, x a ≠ 0 → ∃ y : S →ₐ[K] K, y.comp f = x := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  let good (p : Ideal R) := ∃ a : R, u (f a) ≠ 0 ∧ ∀ x : R →ₐ[K] K,
    p ≤ RingHom.ker x → x a ≠ 0 → ∃ y : S →ₐ[K] K, y.comp f = x
  suffices hh : good ⊥ by
    obtain ⟨a,ha,hl⟩ := hh
    exact ⟨a,ha,fun x => hl x bot_le⟩
  by_contra hn
  obtain ⟨p,hp,hmax⟩ := wellFounded_gt.has_min {p | ¬ good p} ⟨⊥,hn⟩
  have le : p ≤ RingHom.ker (u.comp f) := by
    intro a ha
    by_contra hne
    exact hp ⟨a,hne,fun _ hx hxa => False.elim (hxa (hx ha))⟩
  have cut (b : R) (hb : b ∉ p) : good (p ⊔ Ideal.span {b}) := by
    by_contra hf
    refine hmax _ hf (lt_of_le_not_ge le_sup_left ?_)
    exact fun ht => hb (ht (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))))
  have pr : p.IsPrime := by
    refine ⟨ne_top_of_le_ne_top (RingHom.ker_ne_top _) le,?_⟩
    intro b c hbc
    by_contra! he
    obtain ⟨r,hr,hr'⟩ := cut b he.1
    obtain ⟨s,hs,hs'⟩ := cut c he.2
    apply hp
    refine ⟨r*s,by rw [map_mul,map_mul]; exact mul_ne_zero hr hs,?_⟩
    intro x hx hxrs
    rw [map_mul,mul_ne_zero_iff] at hxrs
    rcases (RingHom.ker_isPrime x).mem_or_mem (hx hbc) with hb | hc
    · exact hr' x (sup_le hx (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))) hxrs.1
    exact hs' x (sup_le hx (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc))) hxrs.2
  obtain ⟨b,hb,hl⟩ := prime_lifts h p le
  obtain ⟨a,ha,ha'⟩ := cut b hb
  apply hp
  refine ⟨a,ha,?_⟩
  intro x hx hxa
  by_cases hxb : x b = 0
  · exact ha' x (sup_le hx (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxb))) hxa
  exact hl x hx hxb


end
end PhaseTwo.EtaleNeighborhood
