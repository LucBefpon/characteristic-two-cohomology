import PhaseTwo.ManuscriptOrbitSmoothPolar
import PhaseTwo.GroundJets

/-!
# Linear and quadratic terms of functions on a null line

The coefficient of degree one defines a tangent vector at zero.
On a subalgebra where this coefficient vanishes, degree two itself
defines a tangent vector. Both tests use the actual reduced cone.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

open Polynomial

def lin (G : AffineGroup K A) (f : G.lie →ₗ[K] K) : G.Cone :=
  G.polyD.restrict (G.model.linear f)

def ev (b : Null G) : G.Cone →ₐ[K] K := coneEval b.val b.property

omit [IsAlgClosed K] in
theorem ev_lin (b : Null G) (f : G.lie →ₗ[K] K) : ev b (lin G f) = f b.val := by
  rw [ev,lin,coneEval_poly,Restricted.atVector_linear]

omit [IsAlgClosed K] in
theorem line_poly (b : Null G) (z : G.Cone) :
    ∃ p : K[X], ∀ c : K, p.eval c = ev (scale b c) z := by
  obtain ⟨q,rfl⟩ := G.polyD.restrict_surjective z
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨C c,fun t => by rw [eval_C,ev,coneEval_poly,Restricted.atVector_C]⟩
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq,map_add,map_add]⟩
  | mul_X a i ha =>
    obtain ⟨p,hp⟩ := ha
    refine ⟨p * (X * C (G.lieBasis.coord i b.val)),fun t => ?_⟩
    rw [eval_mul,eval_mul,eval_X,eval_C,hp,map_mul,map_mul,← G.model.linear_coord]
    change _ * _ = _ * ev _ (lin G (G.lieBasis.coord i))
    rw [ev_lin]
    exact congrArg (_ * ·) (map_smul (G.lieBasis.coord i) t b.val).symm

def coeffAt (b : Null G) (q : ℕ) : G.Cone →ₗ[K] K :=
  (ev b).toLinearMap.comp (coneProj G q)

theorem coeff_at (b : Null G) {z : G.Cone} {p : K[X]}
    (hp : ∀ c : K, p.eval c = ev (scale b c) z) (q : ℕ) :
    p.coeff q = coeffAt b q z :=
  Ground.coeff_projection b z p (fun t => hp t) q

theorem coeff_zero (b : Null G) (z : G.Cone) : coeffAt b 0 z = atZero G z := by
  obtain ⟨p,hp⟩ := line_poly b z
  have hz : scale b 0 = ⟨0,G.local_rsq_zero⟩ := Subtype.ext (zero_smul K _)
  rw [← coeff_at b hp,coeff_zero_eq_eval_zero,hp,hz]
  rfl

theorem coeff_linear (b : Null G) (f : G.lie →ₗ[K] K) :
    coeffAt b 1 (lin G f) = f b.val := by
  have h (t) : (X * C (f b.val)).eval t = ev (scale b t) (lin G f) := by
    rw [eval_mul,eval_X,eval_C,ev_lin]
    exact (map_smul f t b.val).symm
  rw [← coeff_at b h,coeff_X_mul,coeff_C_zero]

theorem coeff_multiply (b : Null G) (y z : G.Cone) :
    coeffAt b 1 (y*z) = atZero G y * coeffAt b 1 z + atZero G z * coeffAt b 1 y ∧
    coeffAt b 2 (y*z) = atZero G y * coeffAt b 2 z + atZero G z * coeffAt b 2 y +
      coeffAt b 1 y * coeffAt b 1 z := by
  obtain ⟨p,hp⟩ := line_poly b y
  obtain ⟨q,hq⟩ := line_poly b z
  have hpq (t) : (p*q).eval t = ev (scale b t) (y*z) := by rw [eval_mul,hp,hq,map_mul]
  rw [← coeff_at b hpq,← coeff_at b hpq,← coeff_zero b,← coeff_zero b z,
    ← coeff_at b hp,← coeff_at b hq,← coeff_at b hp,← coeff_at b hq,
    ← coeff_at b hp,← coeff_at b hq]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  constructor <;> ring

theorem coeff_pair (b : Null G) (f g : G.lie →ₗ[K] K) :
    coeffAt b 2 (lin G f * lin G g) = f b.val * g b.val := by
  rw [(coeff_multiply b _ _).2,coeff_linear,coeff_linear]
  change ev (G := G) ⟨0,G.local_rsq_zero⟩ _ * _ + ev (G := G) ⟨0,G.local_rsq_zero⟩ _ * _ + _ = _
  simp only [ev_lin,map_zero,zero_mul,zero_add]

theorem linear_term (z : G.Cone) : ∃ f : G.lie →ₗ[K] K, coneProj G 1 z = lin G f := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective z
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,Ground.cone_ext fun b => ?_⟩
    have hp (t) : (C c).eval t = ev (scale b t) (G.polyD.restrict (MvPolynomial.C c)) := by
      rw [eval_C,ev,coneEval_poly,Restricted.atVector_C]
    exact (coeff_at b hp 1).symm.trans ((coeff_C_of_ne_zero (by decide)).trans
      (ev_lin b 0).symm)
  | add u v hu hv =>
    obtain ⟨f,hf⟩ := hu
    obtain ⟨g,hg⟩ := hv
    refine ⟨f+g,Ground.cone_ext fun b => ?_⟩
    rw [map_add,map_add,hf,hg,map_add]
    exact (congrArg₂ (· + ·) (ev_lin b f) (ev_lin b g)).trans (ev_lin b (f+g)).symm
  | mul_X u i _ =>
    let z := G.polyD.restrict u
    refine ⟨atZero G z • G.lieBasis.coord i,Ground.cone_ext fun b => ?_⟩
    rw [map_mul,← G.model.linear_coord]
    change coeffAt b 1 (z * lin G (G.lieBasis.coord i)) = ev b (lin G _)
    rw [(coeff_multiply b _ _).1,ev_lin,coeff_linear,LinearMap.smul_apply]
    change _ + ev (G := G) ⟨0,G.local_rsq_zero⟩ _ * _ = _
    simp only [ev_lin,map_zero,zero_mul,add_zero,smul_eq_mul]

end PhaseTwo.ManuscriptOrbit.Smooth
