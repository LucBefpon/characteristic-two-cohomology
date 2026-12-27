import PhaseTwo.ManuscriptChowFreeness

/-!
# Base change of the exact sequence for a residual ideal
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

theorem intersection (hq : Function.Surjective q) (h : BasicOn (q.comp i) s) (J : Ideal R)
    {x : A} (hj : x ∈ Ideal.map i J) (hk : x ∈ RingHom.ker q) :
    ∃ n : ℕ, i (s^n)*x ∈ Ideal.map i J * RingHom.ker q := by
  let := i.toAlgebra
  let := (q.comp i).toAlgebra
  let p : A →ₗ[R] B := { q.toLinearMap.toAddHom with
    map_smul' := by
      intro a b
      change q (a • b) = a • q b
      rw [Algebra.smul_def,map_mul,Algebra.smul_def]
      rfl }
  have hJ : x ∈ J • (⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map]
    exact hj
  obtain ⟨n,hn⟩ := exact_after (p := p) h hq J x hJ hk
  refine ⟨n,?_⟩
  change s^n • x ∈ (Ideal.map (algebraMap R A) J • RingHom.ker q).restrictScalars R
  rw [Ideal.smul_restrictScalars]
  exact hn

def fiberIdeal (i : R →ₐ[F] A) (z : R →ₐ[F] F) : Ideal A := Ideal.map i (RingHom.ker z)

theorem scalar_diff (i : R →ₐ[F] A) (z : R →ₐ[F] F) (x : R) :
    i x - algebraMap F A (z x) ∈ fiberIdeal i z := by
  rw [← i.commutes,← map_sub]
  exact Ideal.mem_map_of_mem i (show z (x - algebraMap F R (z x)) = 0 by
    rw [map_sub,z.commutes,Algebra.algebraMap_self_apply,sub_self])

theorem cancel_scalar {L : Ideal A} (hL : fiberIdeal i z ≤ L) (hs : z s ≠ 0)
    {x : A} (hx : i s * x ∈ L) : x ∈ L := by
  have hz := L.sub_mem hx (L.mul_mem_right x (hL (scalar_diff i z s)))
  rw [sub_mul,sub_sub_cancel,← Algebra.smul_def] at hz
  exact unit_mem (isUnit_iff_ne_zero.mpr hs) (M := L.restrictScalars F) hz

theorem residual_exact {I : Ideal A} {u : A} (hq : Function.Surjective q)
    (hk : RingHom.ker q = cut I u) (h : BasicOn (q.comp i) s) (hs : z s ≠ 0) :
    residual (I ⊔ fiberIdeal i z) u = residual I u ⊔ fiberIdeal i z := by
  apply le_antisymm
  · intro x hx
    let J := fiberIdeal i z
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (show u*x ∈ I ⊔ J from hx)
    have hb' : b ∈ RingHom.ker q := by
      rw [hk,show b = u*x - a by rw [← he,add_sub_cancel_left]]
      exact (cut I u).sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
        (dvd_mul_right u x))) (Ideal.mem_sup_left ha)
    obtain ⟨n,hn⟩ := intersection hq h (RingHom.ker z) hb hb'
    refine cancel_scalar (i := i) (z := z) le_sup_right (s := s^n)
      (by rw [map_pow];exact pow_ne_zero _ hs) ?_
    rw [hk,cut,Ideal.mul_sup] at hn
    obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp hn
    obtain ⟨y,hy,rfl⟩ := Ideal.mem_mul_span_singleton.mp hd
    have ht : u*(i (s^n)*x-y) = i (s^n)*a+c := by
      linear_combination -i (s^n)*he - hcd
    have h₁ : i (s^n)*x-y ∈ residual I u := by
      change u*(i (s^n)*x-y) ∈ I
      rw [ht]
      exact I.add_mem (I.mul_mem_left _ ha) (Ideal.mul_le_right hc)
    exact Submodule.mem_sup.mpr ⟨_,h₁,_,hy,sub_add_cancel _ _⟩
  exact sup_le (fun _ hx => Ideal.mem_sup_left hx)
    (fun _ hx => Ideal.mem_sup_right ((fiberIdeal i z).mul_mem_left _ hx))

end
end PhaseTwo.ManuscriptChow
