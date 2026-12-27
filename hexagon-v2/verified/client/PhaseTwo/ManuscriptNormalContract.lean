import PhaseTwo.ManuscriptNormalApply
import PhaseTwo.ManuscriptNormalProject
import PhaseTwo.ManuscriptNormalLift
import PhaseTwo.ManuscriptOrbitCentral

/-!
# Averaging after multiplication by the correction factor

If the product of a lifted regular function and a downstairs element is
already downstairs, the same equation holds with our averaged lift.
Evaluating at the generic point of the two-torsion subgroup gives the
required identity scheme-theoretically, without division at any point.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}
variable {A₀ : Type} [CommRing A₀] [Algebra K A₀] {G₀ : AffineGroup K A₀}
    {F₀ : G₀.Flag} {d₀ : F₀.Data}
open _root_.PhaseTwo.Rep


theorem Kernel.const (q : Kernel D π) (x : Y.Point K) (hx : x^2 = 1)
    (c : D.Point R) (u : Y.Involutions →ₐ[K] R)
    (he : u.comp (Inversion.restrict Y.σ) =
      (q.j.point c * Point.extend (Algebra.ofId K R) x).eval) (a : G.Involutions) :
    u (π.pullI a) = algebraMap K R (involutionEval x hx (π.pullI a)) := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ a
  rw [Hom.pullI_restrict,← AlgHom.comp_apply,he,involutionEval_restrict,
    ← Hom.point_eval, map_mul,q.over,one_mul]
  rfl

theorem Kernel.along_eval (q : Kernel D π) (x : Y.Point K) (c : D.Point R) (b : B) :
    c.eval ((along q.j x).eval b) =
      (q.j.point c * Point.extend (Algebra.ofId K R) x).eval b := by
  change (Point.extend c.eval (along q.j x)).eval b = _
  rw [along,map_mul]
  have he : c.eval.comp (Algebra.ofId K C) = Algebra.ofId K R :=
    AlgHom.ext fun k => c.eval.commutes k
  have hz : Point.extend c.eval (Point.extend (Algebra.ofId K C) x) =
      Point.extend (Algebra.ofId K R) x := congrArg (fun f => Point.extend f x) he
  rw [hz]
  rfl

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B] [Finite (KernelChars d₀)]

theorem Kernel.recover (q : Kernel (RootKernel.group d₀) π) (hπ : SchemeCover π)
    (hs : Semisimple Y) (x : Y.Point K) (hx : x^2 = 1) (b : B)
    (a v : G.Involutions) (hv : π.pullI v = π.pullI a * Inversion.restrict Y.σ b) :
    involutionEval x hx (π.pullI a) *
      coeffZero K _ (mask K _ * (along q.j x).eval b) = involutionEval x hx (π.pullI v) := by
  let c := twoPoint d₀
  have hc := SchemeKernel.central hπ.isogeny _ (show q.j.point c ∈
    (π.point (R := AddMonoidAlgebra K (Half (KernelChars d₀)))).ker from q.over c)
  have h2 : (q.j.point c)^2 = 1 := by rw [← map_pow,square_point,map_one]
  obtain ⟨u,he⟩ := _root_.PhaseTwo.ManuscriptOrbit.central_translation hs hπ.simply hc h2 x hx
  apply mask_scalar
  have e := congrArg u hv
  rw [map_mul,q.const x hx c u he v,q.const x hx c u he a,
    ← AlgHom.comp_apply u (Inversion.restrict Y.σ),he] at e
  rw [Algebra.smul_def,q.along_eval]
  exact e.symm

end
end PhaseTwo.ManuscriptNormal
