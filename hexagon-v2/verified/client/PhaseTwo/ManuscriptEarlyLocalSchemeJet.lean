import PhaseTwo.ManuscriptEarlyLocalSchemes

/-! # The zero schemes and reduced cones inherit the pointed étale map -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Scaled

variable {D : Differential K A} {E : Differential K B} (s : Scaled D E)
   (y : B →ₐ[K] K) (hy : ∀ b, y (E.d b) = 0)

theorem onZero_point : (zeroAt E y hy).comp s.onZero =
    zeroAt D (y.comp s.f) (s.point y hy) := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := proj_surj D a
  rfl

theorem onCone_point : (coneAt E y hy).comp s.onCone =
    coneAt D (y.comp s.f) (s.point y hy) := by
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := D.restrict_surjective a
  rfl

theorem zero_jet (hf : JetAt s.f y) (hu : y s.u ≠ 0) : JetAt s.onZero (zeroAt E y hy) := by
  intro T _ _ z hz a ha
  have h : z.comp (a.comp (proj D)) = y.comp s.f := by
    rw [← AlgHom.comp_assoc,ha]; rfl
  obtain ⟨b,⟨hb,hbf⟩,ub⟩ := hf T z hz _ h
  have hk (w : B) : b (E.d w) = 0 := by
    obtain ⟨r,hr⟩ := hz
    obtain ⟨c,hc⟩ := s.approximate_mul y hf hu r w
    have hd := preserves_power hb r (d_pow E y hy _ hc)
    rw [hr] at hd
    have he : b (E.d (s.u * s.f c - w)) = 0 := Ideal.mem_bot.mp hd
    rw [map_sub,s.primitive,map_sub,sub_eq_zero] at he
    rw [← he]
    change (b.comp s.f) (D.d c) = _
    rw [hbf,AlgHom.comp_apply,proj_d,map_zero]
  let t : ZeroRing E →ₐ[K] T :=
    Ideal.Quotient.liftₐ E.equations b (fun _ hw => kill_equations E hk hw)
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro w
    obtain ⟨p,rfl⟩ := proj_surj E w
    exact DFunLike.congr_fun hb p
  · apply AlgHom.ext
    intro v
    obtain ⟨p,rfl⟩ := proj_surj D v
    exact DFunLike.congr_fun hbf p
  · rintro l ⟨hl,he⟩
    have eq : l.comp (proj E) = b := by
      apply ub
      constructor
      · rw [← AlgHom.comp_assoc,hl]; rfl
      · rw [← he]; rfl
    apply AlgHom.ext
    intro w
    obtain ⟨p,rfl⟩ := proj_surj E w
    exact DFunLike.congr_fun eq p

theorem cone_jet [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (hf : JetAt s.f y) (hu : y s.u ≠ 0) : JetAt s.onCone (coneAt E y hy) := by
  let := D.cone_reduced
  have he : (coneAt E y hy).comp (reduction E) = zeroAt E y hy := by
    apply AlgHom.ext
    intro x
    obtain ⟨b,rfl⟩ := proj_surj E x
    rfl
  refine PhaseTwo.Rep.jet_reduced ?_ s.reduction_map (reduction_surj D) (reduction_surj E) ?_
  · rw [he]
    exact s.zero_jet y hy hf hu
  · intro x hx
    obtain ⟨m,hm⟩ := (reduction_ker E).mp hx
    exact ⟨m,by rw [hm]; exact Ideal.zero_mem _⟩

end Scaled

end
end PhaseTwo.Manuscript.Local
