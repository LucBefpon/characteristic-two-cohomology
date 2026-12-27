import PhaseTwo.NormalizeLowest

/-!
# Regular families over a torus translate of the small orbit

The coefficient of every order in the companion parameter belongs to
the original orbit ring. Its right derivative along any vector in the
scheme stabilizer vanishes.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open Polynomial
open _root_.PhaseTwo.DefectGood
open scoped TensorProduct

theorem times_line (red : G.Reductive) (u : Null G) (a : A) :
    ∃ p : A[X], ∀ (z : G.Point K) (c : K),
      (p.map z.eval.toRingHom).eval c = (z * line red u c).eval a := by
  simp only [Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    obtain ⟨p,hp⟩ := ht
    obtain ⟨q,hq⟩ := hs
    exact ⟨p+q,fun z c => by rw [Polynomial.map_add,eval_add,hp,hq,map_add]⟩
  | tmul t s =>
    obtain ⟨q,_,hq⟩ := regular_with_derivative red u s
    refine ⟨C t * q.map (algebraMap K A),fun z c => ?_⟩
    have h : z.eval.toRingHom.comp (algebraMap K A) = RingHom.id K :=
      RingHom.ext fun k => z.eval.commutes k
    rw [Polynomial.map_mul,map_C,map_map,h,map_id,eval_mul,eval_C,hq,
      Algebra.TensorProduct.productMap_apply_tmul]
    rfl

def conjugates (red : G.Reductive) (x : Null G) (t : G.Point K) :=
  t * (expPoint red x).val * t⁻¹

theorem coeff_orbit (red : G.Reductive) (x : Null G) (p : A[X]) (q : ℕ) (t : G.Point K) :
    (p.map (conjugates red x t).eval.toRingHom).coeff q =
      t.eval (groupPull red x (Inversion.restrict G.σ (p.coeff q))) := by
  rw [coeff_map,groupPull_apply,atE,involutionEval_restrict,
    show (expPoint red (tr x t)).val = conjugates red x t from expPoint_equivariant red t x]
  rfl

theorem coeff_fixed (red : G.Reductive) (x : Null G) (p : A[X]) (q : ℕ)
    {v : G.lie} (hv : localAd (expPoint red x).val v = v) :
    Cartier.field G v (groupPull red x (Inversion.restrict G.σ (p.coeff q))) = 0 :=
  (orbit_mem_model (G.involutionAction red.smooth) (atE red x)
    (G.separating_of_smooth red.smooth) _).2 v
    ((involution_kernel red.smooth (expPoint red x).property v).mpr hv)

def family (red : G.Reductive) (x u : Null G) (g t : G.Point K) (c : K) : G.Point K :=
  g * (conjugates red x t * line red u c) * g⁻¹

theorem family_zero (red : G.Reductive) (x u : Null G) (g t : G.Point K) :
    family red x u g t 0 = (expPoint red (tr x (g*t))).val := by
  rw [family,line_zero,mul_one,
    show (expPoint red (tr x (g*t))).val = conjugates red x (g*t) from expPoint_equivariant red (g*t) x,
    conjugates,conjugates,mul_inv_rev]
  simp only [mul_assoc]

theorem family_one (red : G.Reductive) (x u : Null G) (g : G.Point K) :
    family red x u g 1 1 = g * ((expPoint red x).val * line red u 1) * g⁻¹ := by
  simp only [family,conjugates,one_mul,inv_one,mul_one]

theorem family_involutive (red : G.Reductive) (x u : Null G)
    {g t : G.Point K} {c : K} (h : Commute (conjugates red x t) (line red u c)) :
    family red x u g t c ^ 2 = 1 := by
  have he (a b : G.Point K) : (a*b*a⁻¹)^2 = a*b^2*a⁻¹ := by
    rw [sq,sq]; simp only [mul_assoc,inv_mul_cancel_left]
  have hp : line red u c ^ 2 = 1 := (expPoint red (scale u c)).property
  rw [family,he,h.mul_pow,conjugates,he,(expPoint red x).property,hp,mul_one,mul_one,
    mul_inv_cancel,mul_one,mul_inv_cancel]

theorem family_polynomial (red : G.Reductive) (x u : Null G) (g : G.Point K) (b : G.Involutions) :
    ∃ p : A[X], ∀ (t : G.Point K) (c : K) (h : family red x u g t c ^ 2 = 1),
      (p.map (conjugates red x t).eval.toRingHom).eval c =
        involutionEval (family red x u g t c) h b := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  obtain ⟨p,hp⟩ := times_line red u ((conjugate g⁻¹).pull a)
  refine ⟨p,fun t c h => ?_⟩
  rw [hp,← Hom.point_eval,conjugate_at,inv_inv,involutionEval_restrict]
  rfl

end
end PhaseTwo.Normalize
