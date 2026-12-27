import PhaseTwo.ManuscriptChowPullback

/-!
# Dimension at an isolated rational point in a scheme fiber
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open CharTwo.OrbitOpen
variable [Algebra F R] [Algebra F A] [Algebra F B]
    {i : R →ₐ[F] A} {q : A →ₐ[F] B} {z : R →ₐ[F] F} {s : R}

open Algebra MvPolynomial

def Normalization (F R : Type) [Field F] [CommRing R] [Algebra F R] :=
  ∃ (σ : Type) (_ : Fintype σ) (f : MvPolynomial σ F →ₐ[F] R),
    Function.Injective f ∧ f.toRingHom.Finite

theorem over_finite {v : A →ₐ[F] F} {P : Ideal A} [P.IsPrime]
    (h : P ≤ RingHom.ker v) {σ : Type} (f : MvPolynomial σ F →ₐ[F] R)
    (hf : f.toRingHom.Finite)
    (he : ∀ j, i (f (X j)) - algebraMap F A (v (i (f (X j)))) ∈ P) :
    Over i (v.comp i) (Ideal.Quotient.mkₐ F P) := by
  let q := Ideal.Quotient.mkₐ F P
  let z := v.comp i
  let w := q.comp i
  have hc : w.comp f = (Algebra.ofId F _).comp (z.comp f) := by
    apply MvPolynomial.algHom_ext
    intro j
    have hh : q (i (f (X j)) - algebraMap F A (v (i (f (X j))))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (he j)
    rw [map_sub,q.commutes,sub_eq_zero] at hh
    exact hh
  have hle : RingHom.ker w ≤ RingHom.ker z := fun x hx =>
    h (Ideal.Quotient.eq_zero_iff_mem.mp (show q (i x) = 0 from hx))
  have hker : RingHom.ker z ≤ RingHom.ker w := by
    let := f.toAlgebra
    let : Module.Finite (MvPolynomial σ F) R := hf
    let : (RingHom.ker z).IsPrime := RingHom.ker_isPrime _
    let : (RingHom.ker w).IsPrime := RingHom.ker_isPrime _
    by_contra hn
    apply (Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ F) (lt_of_le_not_ge hle hn)).not_ge
    intro p hp
    change w (f p) = 0
    have hh := DFunLike.congr_fun hc p
    rw [AlgHom.comp_apply w f,AlgHom.comp_apply _ (z.comp f),show (z.comp f) p = 0 from hp,map_zero] at hh
    exact hh
  intro x
  have hh := hker (show x - algebraMap F R (z x) ∈ RingHom.ker z from by
    rw [RingHom.mem_ker,map_sub,z.commutes,Algebra.algebraMap_self_apply,sub_self])
  rw [RingHom.mem_ker,map_sub,w.commutes,sub_eq_zero] at hh
  exact hh

theorem dimension_bound [IsDomain R] [IsDomain A] [Algebra.FiniteType F A]
    (h : Normalization F R) (i : R →ₐ[F] A) (v : A →ₐ[F] F)
    (hv : ∀ P : Ideal A, P.IsPrime → Over i (v.comp i) (Ideal.Quotient.mkₐ F P) →
      RingHom.ker v ≤ P) :
    trdeg F A ≤ trdeg F R := by
  obtain ⟨σ,hσ,f,hi,hf⟩ := h
  let M := RingHom.ker v
  let : M.IsMaximal := RingHom.ker_isMaximal_of_surjective v
    (fun c => ⟨algebraMap F A c,v.commutes c⟩)
  let d (j : σ) := i (f (X j)) - algebraMap F A (v (i (f (X j))))
  let l := (Finset.univ : Finset σ).toList.map d
  have hiso : Isolated M l := by
    constructor
    · intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      change v (d j) = 0
      simp [d]
    intro P hp hlt he
    exact hlt.not_ge (hv P hp (over_finite hlt.le f hf
      (fun j => he _ (List.mem_map.mpr ⟨j,by simp,rfl⟩))))
  have hd := local_bound F hiso
  rw [trdeg_finite f hi hf,MvPolynomial.trdeg_of_isDomain]
  simpa [l] using hd

end
end PhaseTwo.ManuscriptChow
