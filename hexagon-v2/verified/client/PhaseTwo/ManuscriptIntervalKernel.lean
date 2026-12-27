import PhaseTwo.EtaleNeighborhood

/-! # Corollary 9.4. Equality of the two schemes near the mark

A commutative square with closed embeddings and both horizontal arrows
étale at a marked point becomes Cartesian after shrinking near the mark.
First find one element clearing the entire excess kernel.
-/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

theorem denominator [Algebra.FiniteType K U]
    (hp : Function.Surjective p) (he : g.comp p = r.comp f)
    (hf : JetAt f (v.comp r)) (hg : JetAt g v) :
    ∃ d : U, v (r d) = 1 ∧ ∀ b, r b = 0 → d*b ∈ (RingHom.ker p).map f := by
  let I := (RingHom.ker p).map f
  let a := Ideal.Quotient.mkₐ K I
  have ha : Function.Surjective a := Ideal.Quotient.mkₐ_surjective _ _
  have hk : I ≤ RingHom.ker r := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change (r.comp f) t = 0
    rw [← he,AlgHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
  let b := Ideal.Quotient.liftₐ I r hk
  have hkp : RingHom.ker p ≤ RingHom.ker (a.comp f) := by
    intro t ht
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ht)
  let i := AlgHom.liftOfSurjective p hp (a.comp f) hkp
  have hi : i.comp p = a.comp f := AlgHom.liftOfSurjective_comp p hp _ hkp
  have hbi : b.comp i = g := by
    apply AlgHom.ext
    intro t
    obtain ⟨u,rfl⟩ := hp t
    change b ((i.comp p) u) = (g.comp p) u
    rw [hi,he]
    rfl
  let := Algebra.FiniteType.of_surjective a ha
  let := Algebra.FiniteType.isNoetherianRing K (U ⧸ I)
  have hj : JetAt i (v.comp b) := by
    intro E _ _ z hz e he'
    have h : z.comp (e.comp p) = (v.comp r).comp f := by
      rw [← AlgHom.comp_assoc,he',AlgHom.comp_assoc,hi,← AlgHom.comp_assoc]
      rfl
    obtain ⟨l,⟨hl,hl'⟩,hu⟩ := hf E z hz _ h
    have hlk : I ≤ RingHom.ker l := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro t ht
      change (l.comp f) t = 0
      rw [hl',AlgHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
    let w := Ideal.Quotient.liftₐ I l hlk
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · apply AlgHom.ext
      intro t
      obtain ⟨u,rfl⟩ := ha t
      exact DFunLike.congr_fun hl u
    · apply AlgHom.ext
      intro t
      obtain ⟨u,rfl⟩ := hp t
      change w ((i.comp p) u) = (e.comp p) u
      rw [hi,← hl']
      rfl
    rintro k ⟨hk,hk'⟩
    have hh : k.comp a = l := hu _ ⟨by rw [← AlgHom.comp_assoc,hk]; rfl,
      by rw [AlgHom.comp_assoc,← hi,← AlgHom.comp_assoc,hk']⟩
    apply AlgHom.ext
    intro t
    obtain ⟨u,rfl⟩ := ha t
    exact DFunLike.congr_fun hh u
  have hb : JetAt b v := jet_ascend (by rwa [hbi]) hj
  obtain ⟨t,ht,ht'⟩ := Rep.jet_kills hb
  obtain ⟨d,rfl⟩ := ha t
  refine ⟨d,ht,fun u hu => ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change a (d*u) = 0
  rw [map_mul,ht' (a u) 0 (by rw [map_zero];exact hu),mul_zero]

end
end PhaseTwo.ManuscriptInterval
