import PhaseTwo.ManuscriptStabilizerFractions

/-!
# Cancellation on nonreduced test rings

Introduce a free group coordinate before cancelling a denominator. Only
its nonvanishing as a regular function matters. After cancellation the
identity may be specialized to any point, even a zero of the denominator.
-/
namespace PhaseTwo.ManuscriptStabilizer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open Algebra.TensorProduct _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

variable {R : Type} [CommRing R] [Algebra K R]

theorem cancel [IsDomain A] {b : A} (hb : b ≠ 0) {s t : R ⊗[K] A}
    (h : s * ((1:R) ⊗ₜ[K] b) = t * ((1:R) ⊗ₜ[K] b)) : s = t := by
  apply slice_ext
  intro v
  have hr (z : R ⊗[K] A) :
      slice v (z * ((1:R) ⊗ₜ[K] b)) = slice v z * b := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => rw [tmul_mul_tmul,mul_one,slice_tmul,slice_tmul,smul_mul_assoc]
    | add s t hs ht => rw [add_mul,map_add,hs,ht,map_add,add_mul]
  exact mul_right_cancel₀ hb ((hr s).symm.trans ((congrArg (slice v) h).trans (hr t)))

theorem on_cosets [IsDomain A] (X : G.AlgebraAction B) (x : B →ₐ[K] K) (a : A)
    (b c : B) (hc : X.orbitAt x c ≠ 0) (h : a * X.orbitAt x c = X.orbitAt x b)
    (z : G.Point R) (hz : z ∈ (X.schemeStabilizer x).points R) (y : G.Point R) :
    (y*z).eval a = y.eval a := by
  let l : R →ₐ[K] R ⊗[K] A := includeLeft
  let t : G.Point (R ⊗[K] A) := ⟨includeRight⟩
  let w : G.Point (R ⊗[K] A) := Point.extend l z
  have hw := (X.schemeStabilizer x).extend l z hz
  have he (v : B) : (t*w).eval (X.orbitAt x v) = t.eval (X.orbitAt x v) :=
    DFunLike.congr_fun (right_coset X x t w hw) v
  have ht : (t*w).eval a = t.eval a := by
    apply cancel (R := R) hc
    change (t*w).eval a * t.eval (X.orbitAt x c) = t.eval a * t.eval (X.orbitAt x c)
    rw [← map_mul t.eval,h,← he c,← map_mul,h,he]
  let f := productMap (AlgHom.id K R) y.eval
  have h₁ : Point.extend f t = y := Point.ext (AlgHom.ext (product_right _ _))
  have h₂ : Point.extend f w = z := Point.ext (AlgHom.ext fun u =>
    product_left (AlgHom.id K R) y.eval (z.eval u))
  have hh : (Point.extend f (t*w)).eval a = (Point.extend f t).eval a := congrArg f ht
  rwa [map_mul,h₁,h₂] at hh

end
end PhaseTwo.ManuscriptStabilizer
