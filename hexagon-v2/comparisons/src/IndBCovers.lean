import IndBDescent
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Finiteness.Ideal

/-!
A finite disjoint union of the local trivializing covers is again an
affine fppf cover. We need the binary case and the empty affine.
-/
noncomputable section
namespace IndB.Disjoint
open CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {R S T U M N : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

private theorem separated [Algebra R S] [Algebra R T] {x y : (S × T) ⊗[R] M}
    (h₁ : (LinearMap.fst R S T).rTensor M x = (LinearMap.fst R S T).rTensor M y)
    (h₂ : (LinearMap.snd R S T).rTensor M x = (LinearMap.snd R S T).rTensor M y) :
    x = y := by
  have rep (z : (S × T) ⊗[R] M) :
      (LinearMap.inl R S T).rTensor M ((LinearMap.fst R S T).rTensor M z) +
      (LinearMap.inr R S T).rTensor M ((LinearMap.snd R S T).rTensor M z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
    | tmul p m =>
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,←TensorProduct.add_tmul]
      exact congrArg (fun q : S × T => q ⊗ₜ[R] m) (Prod.ext (add_zero p.1) (zero_add p.2))
  exact (rep x).symm.trans (by rw [h₁,h₂,rep])

private theorem pass {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] (f : M →ₗ[R] N) (p : P →ₗ[R] Q)
    {x y : P ⊗[R] M} (he : f.lTensor P x = f.lTensor P y) :
    f.lTensor Q (p.rTensor M x) = f.lTensor Q (p.rTensor M y) := by
  have h := congrArg (p.rTensor N) he
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,LinearMap.rTensor_comp_lTensor] at h
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,LinearMap.lTensor_comp_rTensor,h]

private theorem flat_pair [Algebra R S] [Algebra R T] (hs : Flat R S) (ht : Flat R T) :
    Flat R (S × T) := by
  intro M N _ _ _ _ f hf x y e
  exact separated (hs f hf (pass f (LinearMap.fst R S T) e))
    (ht f hf (pass f (LinearMap.snd R S T) e))

private theorem flat_retract [Algebra R S] (u : S →ₗ[R] R)
    (hu : ∀ s, algebraMap R S (u s) = s) : Flat R S := by
  intro M N _ _ _ _ f hf x y e
  have h (z : S ⊗[R] M) :
      (Algebra.linearMap R S).rTensor M (u.rTensor M z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul s m => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        Algebra.linearMap_apply,hu]
  have he := flat_of_free (R := R) (S := R) f hf (pass f u e)
  exact (h x).symm.trans (by rw [he,h])

theorem faithful_pair (f : R →+* S) (g : T →+* U)
    (hf : FaithfullyFlat f) (hg : FaithfullyFlat g) :
    FaithfullyFlat (f.prodMap g) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (RingHom.fst R T).toAlgebra
  let := (RingHom.snd R T).toAlgebra
  let := (f.comp (RingHom.fst R T)).toAlgebra
  let := (g.comp (RingHom.snd R T)).toAlgebra
  let : IsScalarTower (R × T) R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower (R × T) T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₁ : Flat (R × T) R :=
    flat_retract (R := R × T) (S := R) {
                   toFun := fun r => (r,0)
                   map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
                   map_smul' := fun a _ => Prod.ext rfl (mul_zero a.2).symm } (fun _ => rfl)
  have h₂ : Flat (R × T) T :=
    flat_retract (R := R × T) (S := T) {
                   toFun := fun t => (0,t)
                   map_add' := fun _ _ => Prod.ext (zero_add _).symm rfl
                   map_smul' := fun a _ => Prod.ext (mul_zero a.1).symm rfl } (fun _ => rfl)
  change FaithfullyFlat (algebraMap (R × T) (S × U))
  apply faithfullyFlat_algebraMap.mpr
  refine ⟨flat_pair (Flat.trans (S := R) h₁ hf.flat) (Flat.trans (S := T) h₂ hg.flat),?_⟩
  intro M _ _ x y h
  have a := congrArg ((LinearMap.fst (R × T) S U).rTensor M) h
  have b := congrArg ((LinearMap.snd (R × T) S U).rTensor M) h
  rw [TensorProduct.mk_apply,TensorProduct.mk_apply,LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul] at a b
  have e₁ := Pure.preimage (R := R × T) (S := R) (T := S) hf.pure
    (x := x) (y := y) a
  have e₂ := Pure.preimage (R := R × T) (S := T) (T := U) hg.pure
    (x := x) (y := y) b
  apply (pure_of_split (R := R × T) (S := R × T) .id rfl) M
  apply separated (S := R) (T := T)
  · exact e₁
  · exact e₂

/-- Product rings over a common base. The two kernels of a single
polynomial presentation are comaximal, so their intersection is f.g. -/
theorem fp_pair (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra.FinitePresentation R S]
    [Algebra.FinitePresentation R T] : Algebra.FinitePresentation R (S × T) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R (S × T))
  let u := (AlgHom.fst R S T).comp f
  let v := (AlgHom.snd R S T).comp f
  have hu : Function.Surjective u := (show Function.Surjective (AlgHom.fst R S T) from
    fun s => ⟨(s,0),rfl⟩).comp hf
  have hv : Function.Surjective v := (show Function.Surjective (AlgHom.snd R S T) from
    fun t => ⟨(0,t),rfl⟩).comp hf
  have h₁ := Algebra.FinitePresentation.ker_fg_of_mvPolynomial u hu
  have h₂ := Algebra.FinitePresentation.ker_fg_of_mvPolynomial v hv
  have h : RingHom.ker u.toRingHom ⊔ RingHom.ker v.toRingHom = ⊤ := by
    obtain ⟨x,hx⟩ := hf (0,1)
    apply (Ideal.eq_top_iff_one _).mpr
    apply Submodule.mem_sup.mpr
    refine ⟨x,?_,1-x,?_,add_sub_cancel _ _⟩
    · change (f x).1 = 0
      rw [hx]
    · change (f (1-x)).2 = 0
      rw [map_sub,map_one,hx]
      exact sub_self (1 : T)
  have e : RingHom.ker f.toRingHom = RingHom.ker u.toRingHom ⊓ RingHom.ker v.toRingHom := by
    apply Ideal.ext
    intro x
    exact ⟨fun h => ⟨congrArg Prod.fst (show f x = 0 from h),
      congrArg Prod.snd (show f x = 0 from h)⟩,fun h => Prod.ext h.1 h.2⟩
  refine ⟨n,f,hf,?_⟩
  rw [e,←Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr h)]
  exact h₁.mul h₂

private theorem fp_fst (R T : Type) [CommRing R] [CommRing T] :
    (RingHom.fst R T).FinitePresentation := by
  apply RingHom.FinitePresentation.of_surjective _ (fun r => ⟨(r,0),rfl⟩)
  have h : RingHom.ker (RingHom.fst R T) = Ideal.span {(0,1)} := by
    apply Ideal.ext
    intro x
    rw [Ideal.mem_span_singleton]
    exact ⟨fun hx => ⟨x,Prod.ext ((show x.1 = 0 from hx).trans (zero_mul _).symm)
      (one_mul _).symm⟩,by
        rintro ⟨p,rfl⟩
        exact zero_mul p.1⟩
  rw [h]
  exact Submodule.fg_span_singleton _

private theorem fp_snd (R T : Type) [CommRing R] [CommRing T] :
    (RingHom.snd R T).FinitePresentation := by
  apply RingHom.FinitePresentation.of_surjective _ (fun t => ⟨(0,t),rfl⟩)
  have h : RingHom.ker (RingHom.snd R T) = Ideal.span {(1,0)} := by
    apply Ideal.ext
    intro x
    rw [Ideal.mem_span_singleton]
    exact ⟨fun hx => ⟨x,Prod.ext (one_mul _).symm
      ((show x.2 = 0 from hx).trans (zero_mul _).symm)⟩,by
        rintro ⟨p,rfl⟩
        exact zero_mul p.2⟩
  rw [h]
  exact Submodule.fg_span_singleton _

theorem presentation_pair (f : R →+* S) (g : T →+* U)
    (hf : f.FinitePresentation) (hg : g.FinitePresentation) :
    (f.prodMap g).FinitePresentation := by
  let := (f.comp (RingHom.fst R T)).toAlgebra
  let := (g.comp (RingHom.snd R T)).toAlgebra
  let : Algebra.FinitePresentation (R × T) S := hf.comp (fp_fst R T)
  let : Algebra.FinitePresentation (R × T) U := hg.comp (fp_snd R T)
  exact RingHom.finitePresentation_algebraMap.mpr (fp_pair (R × T) S U)

theorem cover_pair {K : Type} [Field K] [Algebra K R] [Algebra K S] [Algebra K T] [Algebra K U]
    {f : R →ₐ[K] S} {g : T →ₐ[K] U} (hf : Cover f) (hg : Cover g) : Cover (f.prodMap g) :=
  ⟨faithful_pair _ _ hf.ff hg.ff,presentation_pair _ _ hf.presentation hg.presentation⟩

#print axioms cover_pair

end IndB.Disjoint
