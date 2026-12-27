import PhaseTwo.ManuscriptChowCycles

/-!
# Multiplicities in the residual relation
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

variable [Algebra F R] [Algebra F A]

theorem mem_cut_iff {I : Ideal R} {x y : R} :
    y ∈ cut I x ↔ ∃ z, y - x*z ∈ I := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨z,by simpa using ha⟩
  · rintro ⟨z,hz⟩
    exact Submodule.mem_sup.mpr ⟨_,hz,x*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      sub_add_cancel _ _⟩

theorem length_split (F : Type) [Field F] [Algebra F R] (I : Ideal R) (x : R)
    [Module.Finite F (R ⧸ I)] :
    finrank F (R ⧸ I) = finrank F (R ⧸ residual I x) + finrank F (R ⧸ cut I x) := by
  let q := Ideal.Quotient.mkₐ F I
  let f := Ideal.Quotient.factorₐ F (show I ≤ cut I x from le_sup_left)
  let l := q.toLinearMap.comp (LinearMap.mulLeft F x)
  have hf : Function.Surjective f.toLinearMap := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨q z,rfl⟩
  have he : f.toLinearMap.ker = l.range := by
    ext y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change Ideal.Quotient.mk (cut I x) z = 0 ↔ ∃ w, q (x*w) = q z
    rw [Ideal.Quotient.eq_zero_iff_mem,mem_cut_iff]
    apply exists_congr
    intro w
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.mkₐ_eq_mk F,map_sub,sub_eq_zero,eq_comm]
  have hk : (residual I x).restrictScalars F = l.ker := by
    ext y
    rw [LinearMap.mem_ker]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := x*y)).symm
  let e : (R ⧸ residual I x) ≃ₗ[F] l.range :=
    (Submodule.quotEquivOfEq _ _ hk).trans l.quotKerEquivRange
  have hd := f.toLinearMap.ker.finrank_quotient_add_finrank
  rw [(f.toLinearMap.quotKerEquivOfSurjective hf).finrank_eq,he,← e.finrank_eq,add_comm] at hd
  exact hd.symm

theorem dim_quot (f : R →ₐ[F] A) (I : Ideal R) (h : ∀ x, x ∈ I ↔ f x = 0)
    (hs : Function.Surjective f) : finrank F (R ⧸ I) = finrank F A := by
  have hk : I.restrictScalars F = f.toLinearMap.ker :=
    Submodule.ext fun x => h x
  let e : (R ⧸ I) ≃ₗ[F] A :=
    (Submodule.quotEquivOfEq _ _ hk).trans (f.toLinearMap.quotKerEquivOfSurjective hs)
  exact e.finrank_eq

end
end PhaseTwo.ManuscriptChow
