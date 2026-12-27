import PhaseTwo.RepIntegration
import PhaseTwo.RepDensity

/-! # Extracting the linear coefficient from a dilation-stable subalgebra -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

/-- Dilating the argument of a polynomial with a nonzero linear
coefficient suffices to recover the parameter itself. -/
theorem recover [Infinite K] (P : Submodule K K[X]) (p : K[X]) (hp : p.coeff 1 ≠ 0)
    (h : ∀ c : Kˣ, aeval (C (c : K) * X) p ∈ P) : X ∈ P := by
  classical
  let w (n : ℕ) : Lattice 1 := fun _ => n
  have hw : Function.Injective w := fun _ _ he =>
    Int.ofNat_inj.mp (congrFun he 0)
  let v (a : Lattice 1) := P.mkQ (C (p.coeff (a 0).toNat) * X ^ (a 0).toNat)
  have hv (n : ℕ) : v (w n) = P.mkQ (C (p.coeff n) * X ^ n) := by simp [v,w]
  have hs (t : TorusPoints K 1) :
      ∑ a ∈ p.support.image w, (Lattice.character a t : K) • v a = 0 := by
    rw [Finset.sum_image hw.injOn]
    apply Eq.trans _ ((Submodule.Quotient.mk_eq_zero P).mpr (h (t 0)))
    change _ = P.mkQ (aeval _ p)
    conv_rhs => rw [← p.sum_C_mul_X_pow_eq,Polynomial.sum]
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : (Lattice.character (w n) t : K) = (t 0 : K) ^ n := by
      simp [Lattice.character,w]
    rw [he,hv,← map_smul,map_mul,aeval_C,map_pow,aeval_X,mul_pow,← map_pow,
      Polynomial.smul_eq_C_mul]
    apply congrArg P.mkQ
    change C _ * _ = C (p.coeff n) * _
    ring
  have hm := Lattice.coefficient_zero _ v hs (w 1)
    (Finset.mem_image.mpr ⟨1,Polynomial.mem_support_iff.mpr hp,rfl⟩)
  rw [hv,pow_one,← Polynomial.smul_eq_C_mul,map_smul] at hm
  apply (Submodule.Quotient.mk_eq_zero P).mp
  exact (smul_eq_zero.mp hm).resolve_left hp

theorem surjective_of_dilations [Infinite K] (f : A →ₐ[K] K[X])
    (a : A) (ha : (f a).coeff 1 ≠ 0)
    (h : ∀ c : Kˣ, aeval (C (c : K) * X) (f a) ∈ f.range) : Function.Surjective f := by
  have hx : X ∈ f.range := recover f.range.toSubmodule (f a) ha h
  intro p
  apply (AlgHom.mem_range f).mp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact f.range.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    exact f.range.mul_mem (f.range.algebraMap_mem c) (f.range.pow_mem hx n)

end
end PhaseTwo.DLine
