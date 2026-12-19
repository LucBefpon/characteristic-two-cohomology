import CharTwo.VertexDualityPresentation

/-!
# Extending a perfect trace to polynomial coefficients
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}
    [Fintype σ] (N : Internal W)
    (F : Vertex.Free.Presentation K (fun j a => a ∈ W.space j) d w r g)

open Vertex.Injective

include N F in
theorem dual_elements [Fintype B] [IsDomain R] {b : B} {τ : B ≃ B}
    (ht : ∀ j, w j + w (τ j) = w b) :
    ∃ u : B → R, ∀ j a, F.coord b (u j * a) = F.coord j a := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  have hm : ∀ f : MvPolynomial σ K, algebraMap (MvPolynomial σ K) R f = aeval r f :=
    fun _ => rfl
  choose u hu using fun j => (F.adjoint_bijective hm N ht).2 (Coind.ofLin (F.linearCoord hm j))
  refine ⟨u,fun j a => ?_⟩
  rw [mul_comm]
  exact congrArg (fun z : Coind (MvPolynomial σ K) R (MvPolynomial σ K) => z a) (hu j)

variable [Algebra (PolyRing K σ ι) (MvPolynomial ι R)]
    (hT : ∀ p, algebraMap (PolyRing K σ ι) (MvPolynomial ι R) p = change K ι r p)

def liftCoeff (b : B) : MvPolynomial ι R →ₗ[K] PolyRing K σ ι :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap (F.coord b)).comp
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap)

omit [Algebra (PolyRing K σ ι) (MvPolynomial ι R)] in
theorem liftCoeff_apply (b : B) (p : MvPolynomial ι R) (a : ι →₀ ℕ) :
    (liftCoeff F b p).coeff a = F.coord b (p.coeff a) := rfl

variable [Fintype B]

def traceMap (b : B) : MvPolynomial ι R →ₗ[PolyRing K σ ι] PolyRing K σ ι where
  toFun := liftCoeff F b
  map_add' := map_add _
  map_smul' p t := by
    classical
    change liftCoeff F b (p • t) = p * liftCoeff F b t
    rw [Algebra.smul_def,hT]
    apply MvPolynomial.ext
    intro a
    rw [liftCoeff_apply,MvPolynomial.coeff_mul,map_sum,MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [change_coeff,F.coord_mul_eval,liftCoeff_apply]

include N in
theorem traceMap_pure (b : B) (e : ι → ℕ) (i : ℤ) (t : MvPolynomial ι R)
    (ht : t ∈ (weighted W e).space i) :
    traceMap F hT b t ∈ (polynomials K σ d e).space (i + -(w b : ℤ)) := by
  intro a
  change F.coord b (t.coeff a) ∈ (parameters K σ d).space _
  rw [show i + -(w b : ℤ) - wt e a = i - wt e a - w b by omega]
  exact coord_homogeneous N F b (ht a)

theorem traceMap_apply (b : B) (p : MvPolynomial ι R) (a : ι →₀ ℕ) :
    (traceMap F hT b p).coeff a = F.coord b (p.coeff a) := rfl

omit [Fintype σ] in
include hT in
theorem coeff_scalar (p : PolyRing K σ ι) (c : R) (a : ι →₀ ℕ) :
    (p • (C c : MvPolynomial ι R)).coeff a = aeval r (p.coeff a) * c := by
  rw [Algebra.smul_def,hT,mul_comm,coeff_C_mul,change_coeff,mul_comm]

def cover (b : B) (u : B → R) (hu : ∀ j a, F.coord b (u j * a) = F.coord j a) :
    Trace (PolyRing K σ ι) (MvPolynomial ι R) B where
  tr := traceMap F hT b
  v j := C (g j)
  u j := C (u j)
  recover t := by
    apply MvPolynomial.ext
    intro a
    rw [MvPolynomial.coeff_sum]
    refine Eq.trans ?_ (F.combine_coord (t.coeff a))
    change _ = ∑ j, aeval r (F.coord j (t.coeff a)) * g j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_scalar hT,traceMap_apply,coeff_C_mul,hu]

end
end CharTwo.Canonical.Ambient
