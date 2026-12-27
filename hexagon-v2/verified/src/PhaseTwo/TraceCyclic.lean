import CharTwo.BarStrongAdjoint
import CharTwo.VertexFPolynomialDual
import CharTwo.VertexDualityInput
import CharTwo.StrongRings
import CharTwo.StrongPositive

/-!
# A generator for the Frobenius dual

Compose the perfect relative trace of a symmetric polynomial normalization
with polynomial Cartier extraction. The relative adjunction supplies an
operator on the whole ring. Perfectness and the polynomial duality theorem
show that every Frobenius-linear functional is its multiple.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.Vertex.Injective
open CharTwo.Canonical CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {R : Type} [CommRing R] {C : R →+ R}

structure Generator (C : R →+ R) : Prop where
  linear : FLinear 1 C
  onto : ∃ z, C z = 1
  spans : ∀ f : R →+ R, FLinear 1 f → ∃ a, ∀ x, f x = C (a*x)

theorem Generator.ext (h : Generator C) {a b : R}
    (hab : ∀ x, C (a*x) = C (b*x)) : a = b := by
  obtain ⟨z,hz⟩ := h.onto
  have he : C ((a-b)^2*z) = 0 := by
    rw [pow_two,mul_assoc,sub_mul,map_sub,hab,sub_self]
  rwa [h.linear.square,hz,mul_one,sub_eq_zero] at he

theorem Generator.zero (h : Generator C) {a : R}
    (ha : ∀ x, C (a*x) = 0) : a = 0 := by
  apply h.ext
  intro x
  rw [ha,zero_mul,map_zero]

variable [CharP R 2]

theorem one_step [IsDomain R] (h : Strong R) :
    ∃ f : R →+ R, FLinear 1 f ∧ f 1 = 1 := by
  obtain ⟨e,f,he,hf,h1⟩ := h.positive_one
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  refine ⟨f.comp (iterateFrobenius R 2 k).toAddMonoidHom,?_,?_⟩
  · intro x y
    change f (iterateFrobenius R 2 k (x^2*y)) = x*f (iterateFrobenius R 2 k y)
    rw [map_mul,iterateFrobenius_def,← pow_mul,← pow_succ',hf]
  · change f (iterateFrobenius R 2 k 1) = 1
    rw [map_one,h1]

variable {K σ B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Fintype σ] [Fintype B]

theorem relative [Algebra (Poly σ K) R] [IsDomain R] (hs : Strong R)
    (E : Module.Basis B (Poly σ K) R) (m : R →ₗ[Poly σ K] Poly σ K)
    (hm : Function.Bijective (Coind.adjoint (A := R) m)) :
    ∃ C : R →+ R, Generator C := by
  let f := (cartier K σ).comp m.toAddMonoidHom
  have hf (p : Poly σ K) (x : R) :
      f ((algebraMap (Poly σ K) R p)^(2^1)*x) = p*f x := by
    change cartier K σ (m ((algebraMap (Poly σ K) R p)^2*x)) = p*cartier K σ (m x)
    rw [← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,cartier_mul]
  let C := recoverOperator m hm hf
  have hC : FLinear 1 C := recoverOperator_mul hf m hm
  have htest (x : R) : cartier K σ (m x) = m (C x) := by
    have h := (recoverOperator_iff hf m hm x (C x)).mp rfl 1
    rwa [one_pow,one_mul,one_mul] at h
  have hspan (g : R →+ R) (hg : FLinear 1 g) : ∃ a, ∀ x, g x = C (a*x) := by
    obtain ⟨p,hp⟩ := polynomial_lifts E hg m
    obtain ⟨a,ha⟩ := hm.surjective (Coind.ofLin p)
    have he (x : R) : m (a*x) = p x := by
      rw [mul_comm]
      exact congrArg (fun u : Coind (Poly σ K) R (Poly σ K) => u x) ha
    refine ⟨a,fun x => hm.injective (Coind.ext fun y => ?_)⟩
    change m (y*g x) = m (y*C (a*x))
    rw [← hg.square,← hC.square,mul_left_comm (y^2),← htest,he,hp]
  obtain ⟨g,hg,h1⟩ := one_step hs
  obtain ⟨a,ha⟩ := hspan g hg
  exact ⟨C,hC,⟨a*1,(ha 1).symm.trans h1⟩,hspan⟩

theorem normalized [Algebra K R] [IsDomain R] {W : IndexedAlgebra K R ℤ} {D : ℕ}
    (N : Internal W) (hn : Normalization W D) (hs : Strong R) :
    ∃ C : R →+ R, Generator C := by
  obtain ⟨n,σ,B,hσ,hB,w,r,g,b,τ,P,_,_,ht⟩ := hn
  let := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
  have hm (p : Poly σ K) : algebraMap (Poly σ K) R p = MvPolynomial.aeval r p := rfl
  exact relative hs (P.moduleBasis hm) (P.linearCoord hm b) (P.adjoint_bijective hm N ht)

open CharTwo.AffineGroup
theorem cup {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    ∃ C : G.H →+ G.H, Generator C := by
  obtain ⟨hn,hd⟩ := d.cup_normalization red
  have hs := (d.strong_rings red).1.2
  let := hs.char
  exact normalized G.cupInternal hn hs.strong

end
end PhaseTwo.Trace
