import CharTwo.VertexOrbitOpenTriangle

/-!
# Topological images and inverse images on the whole spectra

This uses the fraction field of the residue domain at an arbitrary
prime. In particular, no passage from closed points to generic points
of an orbit is implicit.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open PrimeSpectrum

theorem residue_test (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    (q : PrimeSpectrum B) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (p : B →ₐ[K] L),
      ∀ b, p b = 0 ↔ b ∈ q.asIdeal := by
  let H := B ⧸ q.asIdeal
  let L := FractionRing H
  let p := (IsScalarTower.toAlgHom K H L).comp (Ideal.Quotient.mkₐ K q.asIdeal)
  refine ⟨L,_,_,p,fun b => ?_⟩
  change algebraMap H L (Ideal.Quotient.mk q.asIdeal b) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective H L),Ideal.Quotient.eq_zero_iff_mem]

theorem locus_field {L : Type} [Field L] [Algebra K L] {q : PrimeSpectrum B}
    (p : B →ₐ[K] L) (hp : ∀ b, p b = 0 ↔ b ∈ q.asIdeal) (U : Set B) :
    q ∈ locus U ↔ Covers p U := by
  change q ∉ zeroLocus U ↔ _
  rw [mem_zeroLocus,Set.not_subset]
  constructor
  · rintro ⟨s,hs,hn⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s,hs,rfl⟩)
      (isUnit_iff_ne_zero.mpr fun e => hn ((hp s).mp e))
  intro h
  by_contra! he
  have hj : Ideal.span (p '' U) ≤ (⊥ : Ideal L) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact (hp b).mpr (he b hb)
  unfold Covers at h
  rw [h] at hj
  exact one_ne_zero (show (1 : L) = 0 from hj trivial)

theorem spectrum_image [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    {i : B →ₐ[K] A} (hi : Function.Injective i) (h : Covers i (charts i)) :
    Set.range (comap i.toRingHom) = locus (charts i) := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨t,rfl⟩
    exact (covers_iff i _).mp h t
  intro hq
  obtain ⟨L,_,_,p,hp⟩ := residue_test K q
  obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h ((locus_field p hp _).mp hq)
  let := hu.injective.nontrivial
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  refine ⟨comap v.toRingHom ⟨M,hM.isPrime⟩,PrimeSpectrum.ext (Ideal.ext fun b => ?_)⟩
  change v (i b) ∈ M ↔ b ∈ q.asIdeal
  rw [←show u (p b) = v (i b) from DFunLike.congr_fun hv.square b,←hp]
  constructor
  · intro hb
    by_contra hn
    exact hM.ne_top (M.eq_top_of_isUnit_mem hb ((isUnit_iff_ne_zero.mpr hn).map u))
  intro hb
  rw [hb,map_zero]
  exact M.zero_mem

theorem spectrum_preimage {D : Type} [CommRing D] [Algebra K D]
    {i : B →ₐ[K] A} {j : D →ₐ[K] A} {σ : B →ₐ[K] D}
    [Algebra.FiniteType K A] [IsDomain A] [Algebra.FiniteType K B] [Algebra.FiniteType K D]
    (e : j.comp σ = i) (sq : Local.Squares σ.toRingHom)
    (hi : Function.Injective i) (h : Covers i (charts i))
    (hj : Function.Injective j) (k : Covers j (charts j)) :
    comap σ.toRingHom ⁻¹' locus (charts i) = locus (charts j) := by
  apply Set.ext
  intro q
  obtain ⟨L,_,_,p,hp⟩ := residue_test K q
  have he : ∀ b, (p.comp σ) b = 0 ↔ b ∈ (comap σ.toRingHom q).asIdeal := fun b => hp (σ b)
  rw [Set.mem_preimage,locus_field _ he,locus_field _ hp]
  exact covers_triangle e sq hi h hj k p

end
end CharTwo.OrbitOpen
