import PhaseTwo.SpanOrbit

/-! # The actual Lie closure, its points and its dilation lines -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank


def lieLine (v : G.lie) : G.Q →ₐ[K] K[X] :=
  MvPolynomial.aeval (R := K) (fun i => C (G.model.basis.repr v i) * X)

omit [IsAlgClosed K] in
theorem lieLine_eval (v : G.lie) (p : G.Q) (t : K) :
    (lieLine v p).eval t = G.model.atVector (t • v) p := by
  have he : (aeval t).comp (lieLine v) = G.model.atVector (t • v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,lieLine,MvPolynomial.aeval_X,map_mul,aeval_C,aeval_X,
      G.model.atVector_X,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm,
      Algebra.algebraMap_self_apply]
  exact (congrFun (coe_aeval_eq_eval t) _).symm.trans (DFunLike.congr_fun he p)

theorem lieLine_linear (v : G.lie) (f : Module.Dual K G.lie) :
    lieLine v (G.model.linear f) = C (f v) * X := by
  apply Polynomial.funext
  intro t
  rw [lieLine_eval,G.model.atVector_linear,map_smul,smul_eq_mul,eval_mul,eval_C,eval_X,mul_comm]

theorem lieLine_zero (red : G.Reductive) (x : Null G) (g : G.Point K) {p : G.Q}
    (h : lieRestrict x p = 0) : lieLine (localAd g x.val) p = 0 := by
  apply eq_zero_of_nonzero_eval
  intro t ht
  obtain ⟨u,hu⟩ := PhaseTwo.Rep.scalable red x.property (Units.mk0 t ht)
  change localAd u x.val = t • x.val at hu
  rw [lieLine_eval,← map_smul,← hu,← localAd_mul]
  exact (lie_zero red x p).mp h _

/-- The actual points cut out by the embedded orbit closure. -/
def closure (x : Null G) : Set G.lie :=
  {v | ∀ p : G.Q, lieRestrict x p = 0 → G.model.atVector v p = 0}

omit [IsAlgClosed K] in
theorem mem_closure (x : Null G) (v : G.lie) :
    v ∈ closure x ↔ ∃ b : Coord x.property →ₐ[K] K, b.comp (lieRestrict x) =
      G.model.atVector v := by
  constructor
  · intro h
    exact ⟨_,AlgHom.liftOfSurjective_comp (lieRestrict x) (lie_surj x)
      (G.model.atVector v) (fun f hf => h f hf)⟩
  rintro ⟨b,h⟩ p hp
  rw [← h,AlgHom.comp_apply,hp,map_zero]

theorem zero_closure (red : G.Reductive) (x : Null G) : 0 ∈ closure x := by
  intro p hp
  simpa only [lieLine_eval,zero_smul,eval_zero] using
    congrArg (Polynomial.eval (0 : K)) (lieLine_zero red x 1 hp)

theorem closure_span (red : G.Reductive) (x : Null G) :
    Submodule.span K (closure x) = orbitSpan x.val := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    apply orbit_test
    intro f hf
    rw [← G.model.atVector_linear f v]
    apply hv
    rw [lie_zero red]
    intro g
    rw [G.model.atVector_linear,hf]
  apply orbit_le.mpr
  intro g
  apply Submodule.subset_span
  intro p hp
  exact (lie_zero red x p).mp hp g

def lieOrigin (red : G.Reductive) (x : Null G) : Coord x.property →ₐ[K] K :=
  ((mem_closure x 0).mp (zero_closure red x)).choose

theorem lieOrigin_apply (red : G.Reductive) (x : Null G) (p : G.Q) :
    lieOrigin red x (lieRestrict x p) = G.model.atVector 0 p :=
  DFunLike.congr_fun ((mem_closure x 0).mp (zero_closure red x)).choose_spec p

def lieRay (red : G.Reductive) (x : Null G) (g : G.Point K) : Coord x.property →ₐ[K] K[X] :=
  AlgHom.liftOfSurjective (lieRestrict x) (lie_surj x) (lieLine (localAd g x.val))
    (fun _ h => lieLine_zero red x g h)

theorem lieRay_apply (red : G.Reductive) (x : Null G) (g : G.Point K) (p : G.Q) :
    lieRay red x g (lieRestrict x p) = lieLine (localAd g x.val) p :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem lieRay_const (red : G.Reductive) (x : Null G) (g : G.Point K) (b : Coord x.property) :
    (lieRay red x g b).coeff 0 = lieOrigin red x b := by
  obtain ⟨p,rfl⟩ := lie_surj x b
  rw [lieRay_apply,lieOrigin_apply,coeff_zero_eq_eval_zero,lieLine_eval,zero_smul]

omit [CharP K 2] [IsAlgClosed K] in
theorem first_mul (p q : K[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + q.coeff 0 * p.coeff 1 := by
  have he : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [coeff_mul,he,Finset.sum_pair (by decide : (0,1) ≠ ((1,0) : ℕ × ℕ))]
  exact congrArg (_ + ·) (mul_comm _ _)

def lieVelocity (red : G.Reductive) (x : Null G) (g : G.Point K) :
    tangentSpace (lieOrigin red x) :=
  ⟨(lcoeff K 1).comp (lieRay red x g).toLinearMap, by
    intro f h
    change (lieRay red x g (f*h)).coeff 1 = lieOrigin red x f * (lieRay red x g h).coeff 1 +
      lieOrigin red x h * (lieRay red x g f).coeff 1
    rw [map_mul,first_mul,lieRay_const,lieRay_const]⟩

end
end PhaseTwo.Span
