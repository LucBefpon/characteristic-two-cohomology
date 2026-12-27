import PhaseTwo.EtaleNeighborhoodVariation

/-! # Recognizing étaleness by the explicit Jacobian presentation -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

variable {D : Type} [CommRing D] [Algebra R D]

theorem SquareZero.of_equiv (h : SquareZero R S) (e : S ≃ₐ[R] D) : SquareZero R D := by
  intro T _ _ I hi
  let q := Ideal.Quotient.mkₐ R I
  constructor
  · intro a b he
    apply (AlgHom.cancel_right (f := e.toAlgHom) e.surjective).mp
    apply (h I hi).injective
    exact congrArg (fun l : D →ₐ[R] T ⧸ I => l.comp e.toAlgHom) he
  intro v
  obtain ⟨b,hb⟩ := (h I hi).surjective (v.comp e.toAlgHom)
  refine ⟨b.comp e.symm.toAlgHom,AlgHom.ext fun d => ?_⟩
  have he : q (b (e.symm d)) = v (e (e.symm d)) := DFunLike.congr_fun hb (e.symm d)
  rwa [AlgEquiv.apply_symm_apply] at he

theorem SquareZero.away (h : SquareZero R S) (t : S) :
    SquareZero R (Localization.Away t) := by
  intro T _ _ I hi
  let q := Ideal.Quotient.mkₐ R I
  let A := Localization.Away t
  let z := Algebra.algHom R S A
  constructor
  · intro a b he
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    apply (h I hi).injective
    exact congrArg (fun l : A →ₐ[R] T ⧸ I => l.comp z) he
  intro u
  obtain ⟨a,ha⟩ := (h I hi).surjective (u.comp z)
  have ht : IsUnit (q (a t)) := by
    change IsUnit ((q.comp a) t)
    rw [ha]
    exact (IsLocalization.Away.algebraMap_isUnit (S := A) t).map u
  have hu : IsUnit (a t) := by
    obtain ⟨b,hb⟩ := Ideal.Quotient.mkₐ_surjective R I (↑ht.unit⁻¹)
    have hx : 1-a t*b ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (1-a t*b) = 0
      rw [map_sub,map_one,map_mul,show q b = _ from hb,ht.mul_val_inv,sub_self]
    have hn : IsNilpotent (1 - a t*b) :=
      ⟨2,Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow hx 2)⟩
    exact isUnit_of_mul_isUnit_left (by simpa only [sub_sub_cancel] using hn.isUnit_one_sub :
      IsUnit (a t*b))
  let l : A →ₐ[R] T := IsLocalization.Away.liftAlgHom t hu
  refine ⟨l,IsLocalization.algHom_ext (Submonoid.powers t) ?_⟩
  have he : l.comp z = a := AlgHom.ext fun x =>
    IsLocalization.Away.lift_eq t (g := a.toRingHom) hu x
  change (q.comp l).comp z = u.comp z
  rw [AlgHom.comp_assoc,he]
  exact ha

theorem Jacobian.squareZero [CharP R 2] (h : Jacobian R S) : SquareZero R S := by
  obtain ⟨_,Q,t,_,⟨e⟩⟩ := h
  exact SquareZero.of_equiv (SquareZero.away (squareZero_equations Q) t) e

omit [Algebra R S] in
theorem jacobian_iff {K : Type} [Field K] [Algebra K R] [Algebra K S] [IsAlgClosed K]
    [CharP K 2] [Algebra.FiniteType K R] [Algebra.FiniteType K S] [Nontrivial S]
    {f : R →ₐ[K] S} :
    Etale.Certificate f ↔ (letI := f.toRingHom.toAlgebra; Jacobian R S) := by
  refine ⟨jacobian,fun h => ?_⟩
  let := f.toRingHom.toAlgebra
  let := f.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  change Jacobian R S at h
  exact Etale.Lifts.certificate (SmallLifts.lifts (small_lifts (f := f) h.squareZero))


end
end PhaseTwo.EtaleNeighborhood
