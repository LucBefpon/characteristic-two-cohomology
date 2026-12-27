import PhaseTwo.EtaleNeighborhoodSquareZero

/-! # Comparison with finite presentation and the ordinary square-zero test -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}

variable {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]

def SmallLifts (f : R →ₐ[K] S) : Prop :=
  ∀ ⦃D E : Type⦄ [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    ⦃z : D →ₐ[K] E⦄, Function.Surjective z → (RingHom.ker z)^2 = ⊥ →
    ∀ (a : R →ₐ[K] D) (u : S →ₐ[K] E), z.comp a = u.comp f →
      ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a

theorem small_lifts (h : letI := f.toRingHom.toAlgebra; SquareZero R S) :
    SmallLifts f := by
  intro D E _ _ _ _ z hz hn a v he
  let := f.toRingHom.toAlgebra
  let := a.toRingHom.toAlgebra
  let := (z.comp a).toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let : IsScalarTower K R D := IsScalarTower.of_algebraMap_eq fun k => (a.commutes k).symm
  let p : D →ₐ[R] E := { z.toRingHom with commutes' := fun _ => rfl }
  let u : S →ₐ[R] E := { v.toRingHom with commutes' := fun r => DFunLike.congr_fun he.symm r }
  change SquareZero R S at h
  have hb := h.surjection p hz hn
  obtain ⟨b,hb'⟩ := hb.surjective u
  refine ⟨b.restrictScalars K,⟨AlgHom.ext (fun s => DFunLike.congr_fun hb' s),
    AlgHom.ext (fun r => b.commutes r)⟩,?_⟩
  rintro c ⟨hc,hc'⟩
  let w : S →ₐ[R] D := { c.toRingHom with commutes' := fun r => DFunLike.congr_fun hc' r }
  have he' : w = b := hb.injective
    ((show p.comp w = u from AlgHom.ext fun s => DFunLike.congr_fun hc s).trans hb'.symm)
  exact AlgHom.ext fun s => DFunLike.congr_fun he' s

theorem SmallLifts.power (h : SmallLifts f) (n : ℕ) :
    ∀ ⦃D E : Type⦄ [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
      ⦃z : D →ₐ[K] E⦄, Function.Surjective z → (RingHom.ker z)^(n+1) = ⊥ →
      ∀ (a : R →ₐ[K] D) (u : S →ₐ[K] E), z.comp a = u.comp f →
        ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  induction n with
  | zero =>
    intro D E _ _ _ _ z hz hn
    apply h hz
    rw [pow_one] at hn
    rw [pow_two,hn,Ideal.bot_mul]
  | succ n ih =>
    intro D E _ _ _ _ z hz hn a u ha
    obtain ⟨L,_,_,p,y,hp,hp',hy,hp₂,hy'⟩ := peel hz hn
    obtain ⟨b,⟨hb,hb'⟩,hb₁⟩ := ih hy hy' (p.comp a) u
      (by rw [← AlgHom.comp_assoc,hp,ha])
    obtain ⟨c,⟨hc,hc'⟩,hc₁⟩ := h hp' hp₂ a b hb'.symm
    refine ⟨c,⟨by rw [← hp,AlgHom.comp_assoc,hc,hb],hc'⟩,?_⟩
    rintro d ⟨hd,hd'⟩
    exact hc₁ d ⟨hb₁ _ ⟨by rw [← AlgHom.comp_assoc,hp,hd],
      by rw [AlgHom.comp_assoc,hd']⟩,hd'⟩

theorem SmallLifts.lifts (h : SmallLifts f) : Lifts f := by
  intro D E _ _ _ _ z hz hn
  obtain ⟨n,hn⟩ := hn
  apply SmallLifts.power h n hz
  rw [pow_succ,hn,zero_mul]
  rfl

/-- Equivalent to the finite-presentation and square-zero-quotient
formulation of étaleness, for arbitrary affine algebras over the base field. -/
theorem certificate_iff :
    Certificate f ↔ (letI := f.toRingHom.toAlgebra
      Algebra.FinitePresentation R S ∧ SquareZero R S) := by
  let := f.toRingHom.toAlgebra
  constructor
  · intro h
    exact ⟨h.presentation,fun _ _ _ I hi => (Lifts.relative h.lifts) I ⟨2,hi⟩⟩
  rintro ⟨hp,h⟩
  exact ⟨hp,SmallLifts.lifts (small_lifts (f := f) h)⟩


end
end PhaseTwo.EtaleNeighborhood
