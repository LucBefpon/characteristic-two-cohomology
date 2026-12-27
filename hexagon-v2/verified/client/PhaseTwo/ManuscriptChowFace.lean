import PhaseTwo.ManuscriptChowGenerate

/-!
# Recognition of a fiber by its universal property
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

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

def Equation (r : D →ₐ[F] A) (t : A) (c : F) (I : Ideal D) :=
  ∀ x, x ∈ I ↔ delta t c ∣ r x

theorem map_delta (q : A →ₐ[F] B) (t : A) (c : F) : q (delta t c) = delta (q t) c := by
  rw [delta,map_sub,q.commutes,delta]

theorem ring_onto {r : D →ₐ[F] A} {t : A} (hg : Generated F r t) (c : F) (y : A) :
    ∃ x, delta t c ∣ y - r x := by
  let I := Ideal.span ({delta t c} : Set A)
  let q := Ideal.Quotient.mkₐ F I
  let U := (q.comp r).range.comap q
  have h : y ∈ U := by
    apply hg
    · have he : q t = q (algebraMap F A c) := by
        rw [← sub_eq_zero,← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      exact ⟨algebraMap F D c,by
        change q (r (algebraMap F D c)) = q t
        rw [r.commutes,he]⟩
    · exact fun x => ⟨x,rfl⟩
  obtain ⟨x,hx⟩ := h
  refine ⟨x,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change q (y - r x) = 0
  rw [map_sub,sub_eq_zero]
  exact hx.symm

theorem recognize {r : D →ₐ[F] A} {t : A} {c : F} {I : Ideal D}
    (h : ∀ (B : Type) [CommRing B] [Algebra F B] (q : A →ₐ[F] B),
      q (delta t c) = 0 → I ≤ RingHom.ker (q.comp r))
    (f : A →ₐ[F] D ⧸ I) (hf : f (delta t c) = 0)
    (he : f.comp r = Ideal.Quotient.mkₐ F I) : Equation r t c I := by
  intro x
  constructor
  · intro hx
    let J := Ideal.span ({delta t c} : Set A)
    let p := Ideal.Quotient.mkₐ F J
    have hp : p (delta t c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show p (r x) = 0 from h _ p hp hx))
  rintro ⟨u,hu⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ F I x = 0
  rw [← he,AlgHom.comp_apply,hu,map_mul,hf,zero_mul]

theorem EndAt.eqn {r : D →ₐ[F] A} {t : A} {c : F} {I : Ideal D}
    (h : EndAt r t c I) : Equation r t c I := h.ker

theorem Equation.lift {r : D →ₐ[F] A} {t : A} {c : F} {I : Ideal D}
    (h : Equation r t c I) (ho : ∀ y, ∃ x, delta t c ∣ y - r x)
    (p : D →ₐ[F] B) (hp : I ≤ RingHom.ker p) :
    ∃ q : A →ₐ[F] B, q (delta t c) = 0 ∧ q.comp r = p := by
  let J := Ideal.span ({delta t c} : Set A)
  let v := Ideal.Quotient.mkₐ F J
  let u := Ideal.Quotient.mkₐ F I
  have hk (x : D) : x ∈ I ↔ v (r x) = 0 := (h x).trans
    (Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm)
  let f := Ideal.Quotient.liftₐ I (v.comp r) (fun x hx => (hk x).mp hx)
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective F I x
    intro hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hk y).mpr hy)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective F J x
    obtain ⟨z,hz⟩ := ho y
    refine ⟨u z,?_⟩
    change v (r z) = v y
    rw [eq_comm,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hz)
  let e := AlgEquiv.ofBijective f ⟨hi,hs⟩
  let w := Ideal.Quotient.liftₐ I p (fun _ hx => hp hx)
  refine ⟨w.comp (e.symm.toAlgHom.comp v),?_,?_⟩
  · have hv : v (delta t c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hv,map_zero,map_zero]
  apply AlgHom.ext
  intro x
  change w (e.symm (e (u x))) = p x
  rw [e.symm_apply_apply]
  rfl

end
end PhaseTwo.ManuscriptChow
