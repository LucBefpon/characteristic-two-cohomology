import PhaseTwo.MultiplicityEqual

/-!
# Recognition of the actual rational points on the two orbit closures
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {f : Tangent m →ₐ[K] B}

theorem vertex_proper [Nontrivial B] (hf : Function.Surjective f)
    (hg : Graded (RingHom.ker f)) : vertex f ≠ ⊤ := by
  intro h
  obtain ⟨x,hx,he⟩ := (vertex_mem hf 1).mp ((Ideal.eq_top_iff_one _).mp h)
  have hy : (1 : Tangent m) - x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,map_one,he,sub_self]
  have h₁ : (1 : Tangent m) ∈ piece K m 0 :=
    mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩
  have hz := hg _ hy 0
  rw [map_sub,project_eq h₁,hx,sub_zero,RingHom.mem_ker,map_one] at hz
  exact one_ne_zero hz

theorem map_rational (e : R →ₐ[K] K) (p : R →ₐ[K] B) (hp : Function.Surjective p) :
    Rational K ((RingHom.ker e).map p.toRingHom) := by
  intro b
  obtain ⟨r,rfl⟩ := hp b
  refine ⟨e r,?_⟩
  rw [← p.commutes,← map_sub]
  exact Ideal.mem_map_of_mem p.toRingHom (show r - algebraMap K R (e r) ∈ RingHom.ker e by
    rw [RingHom.mem_ker,map_sub,e.commutes,Algebra.algebraMap_self_apply,sub_self])

theorem residual_point (I : Ideal B) (hi : I ≠ ⊤)
    (e : R →ₐ[K] K) (p : R →ₐ[K] B) (hp : Function.Surjective p)
    (he : ∀ a, e a = 0 → p a ∈ I) :
    ∃ z : B →ₐ[K] K, z.comp p = e ∧ RingHom.ker z = I := by
  have h (a : R) : p a ∈ I ↔ e a = 0 := by
    refine ⟨?_,he a⟩
    intro ha
    by_contra hne
    have ht := he (a - algebraMap K R (e a)) (by
      rw [map_sub,e.commutes,Algebra.algebraMap_self_apply,sub_self])
    rw [map_sub,p.commutes] at ht
    have hl := I.sub_mem ha ht
    rw [sub_sub_cancel] at hl
    exact hi (I.eq_top_of_isUnit_mem hl ((isUnit_iff_ne_zero.mpr hne).map _))
  let g := Ideal.quotientKerAlgEquivOfSurjective hp
  let z := (Ideal.Quotient.liftₐ (RingHom.ker p) e (fun a ha =>
    (h a).mp (by rw [show p a = 0 from ha]; exact I.zero_mem))).comp g.symm.toAlgHom
  have hz : z.comp p = e := by
    ext a
    have h' : g (Ideal.Quotient.mk _ a) = p a :=
      Ideal.quotientKerAlgEquivOfSurjective_mk hp _
    change z (p a) = e a
    unfold z
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,← h',AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨z,hz,?_⟩
  ext b
  obtain ⟨a,rfl⟩ := hp b
  rw [RingHom.mem_ker,h,← hz]
  rfl

theorem map_point (e : R →ₐ[K] K) (p : R →ₐ[K] B) (hp : Function.Surjective p)
    (hi : (RingHom.ker e).map p.toRingHom ≠ ⊤) :
    ∃ z : B →ₐ[K] K, z.comp p = e ∧ RingHom.ker z = (RingHom.ker e).map p.toRingHom :=
  residual_point _ hi e p hp (fun _ h => Ideal.mem_map_of_mem p.toRingHom h)

end
end PhaseTwo.Multiplicity
