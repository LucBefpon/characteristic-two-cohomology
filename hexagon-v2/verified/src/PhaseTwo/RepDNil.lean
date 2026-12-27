import PhaseTwo.RepDChange

/-!
# Nilpotent base change in a lifting problem
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open CharTwo.OrbitOpen

variable {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {i : R →ₐ[K] T} {z : R →ₐ[K] S} {j : S →ₐ[K] U} {w : T →ₐ[K] U}

theorem nil_square (i : R →ₐ[K] T) (hz : Function.Surjective z)
    (hn : IsNilpotent (RingHom.ker z)) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra K U) (j : S →ₐ[K] U) (w : T →ₐ[K] U),
      Cartesian i z j w ∧ Function.Surjective w ∧ IsNilpotent (RingHom.ker w) := by
  let I := (RingHom.ker z).map i
  let w := Ideal.Quotient.mkₐ K I
  have hk : RingHom.ker z ≤ RingHom.ker (w.comp i) :=
    fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i hr)
  let j := AlgHom.liftOfSurjective z hz (w.comp i) hk
  have he : j.comp z = w.comp i := AlgHom.liftOfSurjective_comp _ _ _ _
  have hw : Function.Surjective w := Ideal.Quotient.mkₐ_surjective K I
  refine ⟨T ⧸ I,inferInstance,inferInstance,j,w,⟨he,?_⟩,hw,?_⟩
  · intro W _ _ l r h
    have hc : I ≤ RingHom.ker r := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change r (i a) = 0
      rw [← AlgHom.comp_apply,← h,AlgHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
    let q := Ideal.Quotient.liftₐ I r hc
    refine ⟨q,⟨?_,rfl⟩,?_⟩
    · apply AlgHom.ext
      intro b
      obtain ⟨a,rfl⟩ := hz b
      have h' : (q.comp j).comp z = l.comp z := by
        rw [AlgHom.comp_assoc,he,h]
        rfl
      exact DFunLike.congr_fun h' a
    rintro q' ⟨_,hq'⟩
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := hw a
    exact DFunLike.congr_fun hq' b
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,?_⟩
  have he' : RingHom.ker w = I := Ideal.Quotient.mkₐ_ker K _
  rw [he',show I = (RingHom.ker z).map i from rfl,← Ideal.map_pow,hn]
  exact Ideal.map_bot

theorem nil_detects (hi : Fppf i.toRingHom) (h : Cartesian i z j w) :
    Function.Injective j := by
  obtain ⟨_,_,_,u,v,hu,hv⟩ := fppf_square hi z
  obtain ⟨l,⟨hl,_⟩,_⟩ := h.lift u v hv.square
  intro a b he
  apply hu.injective
  rw [← hl,AlgHom.comp_apply,AlgHom.comp_apply,he]

end PhaseTwo.Rep
