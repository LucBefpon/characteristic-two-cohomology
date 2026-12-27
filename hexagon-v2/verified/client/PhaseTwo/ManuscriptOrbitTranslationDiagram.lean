import PhaseTwo.ManuscriptOrbitTranslationKernel

/-!
# Two test points of a single fiber

The dual family gives a direct separation argument. A bilinear
relation on pairs of generic translates holds on every pair over a
single point downstairs, including nonreduced test points.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


variable {j : D.Hom Y} {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : C →ₐ[K] L}

def value (Y : AffineGroup K A) (φ : A →ₐ[K] L) (x : L →ₐ[K] R) : Y.Point R := ⟨x.comp φ⟩

structure Diagram (j : D.Hom Y) (z : Y.Point B) (L : Subalgebra K A)
    (φ : A →ₐ[K] L) (f : C →ₐ[K] L) where
  μ : B →ₗ[K] K
  p : L → C
  coaction : value Y φ ((co j).comp L.val) =
    Point.extend includeLeft z * value Y φ (includeRight.comp L.val)
  fixed : ∀ c, Fixed j (f c).val
  projection : ∀ a, (f (p a)).val = project j μ a.val
  dual : ∃ (I : Type) (_ : Fintype I) (u : I → L) (b : I → A),
    ∀ a : L, ∑ i, f (p (u i * a)) * φ (b i) = a

namespace Diagram
variable (h : Diagram j z L φ f) {x y : L →ₐ[K] R}
include h

theorem equal (hxy : x.comp f = y.comp f) (he : value Y φ x = value Y φ y) :
    x = y := by
  obtain ⟨I,fi,u,b,hd⟩ := h.dual
  have e : x.comp φ = y.comp φ := congrArg Point.eval he
  apply AlgHom.ext
  intro a
  rw [← hd a,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hxy _) (DFunLike.congr_fun e _)

theorem transfer {I : Type} (s : Finset I) (a b : I → L) (hxy : x.comp f = y.comp f)
    (he : ∑ i ∈ s, co j (a i).val * (1 ⊗ₜ[K] (b i).val) = 0) :
    ∑ i ∈ s, x (a i) * y (b i) = 0 := by
  have hs (v : L) : ∑ i ∈ s, f (h.p (v * a i)) * b i = 0 := by
    apply Subtype.ext
    change L.val (∑ i ∈ s, f (h.p (v * a i)) * b i) = 0
    rw [map_sum]
    have ht := congrArg (slice h.μ) (congrArg (co j v.val * ·) he)
    rw [mul_zero,map_zero,Finset.mul_sum,map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    rw [← mul_assoc,← map_mul,sliced_mul,map_mul]
    exact congrArg (· * (b i).val) (h.projection (v * a i))
  obtain ⟨J,fj,u,c,hd⟩ := h.dual
  calc
    _ = ∑ i ∈ s, ∑ l, x (φ (c l)) * y (f (h.p (u l * a i)) * b i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => lhs; rw [← hd (a i)]
      rw [map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul,map_mul,show x (f (h.p (u l * a i))) = y (f (h.p (u l * a i))) from
        DFunLike.congr_fun hxy _,mul_comm _ (x (φ (c l))),mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro l _
      rw [← Finset.mul_sum,← map_sum,hs,map_zero,mul_zero]

theorem difference (hxy : x.comp f = y.comp f) (a : A) (ha : z.eval a = 0) :
    (value Y φ x * (value Y φ y)⁻¹).eval a = 0 := by
  let v : L →ₐ[K] B ⊗[K] A := (co j).comp L.val
  let w : L →ₐ[K] B ⊗[K] A := includeRight.comp L.val
  have hz : (value Y φ v * (value Y φ w)⁻¹).eval a = 0 := by
    rw [show value Y φ v = Point.extend includeLeft z * value Y φ w from h.coaction,
      mul_inv_cancel_right]
    change z.eval a ⊗ₜ[K] (1 : A) = 0
    rw [ha,TensorProduct.zero_tmul]
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset (Y.Δ a)
  rw [Point.mul_eval,hs,map_sum] at hz ⊢
  simp only [productMap_apply_tmul,Point.inv_eval] at hz ⊢
  exact h.transfer s (fun i => φ i.1) (fun i => φ (Y.σ i.2)) hxy hz

end Diagram
end PhaseTwo.ManuscriptOrbit.Translation
