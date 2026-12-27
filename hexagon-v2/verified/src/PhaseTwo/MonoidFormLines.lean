import PhaseTwo.MonoidFormLattice

/-! # Rational monomial lines have multiplicatively compatible generators -/
namespace PhaseTwo.MonoidForm
noncomputable section
open CharTwo AddMonoidAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {n : ℕ} {M : AddSubmonoid (Lattice n)}
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  {e : R →+* AddMonoidAlgebra L M}

def Realized (e : R →+* AddMonoidAlgebra L M) (m : M) (u : Additive Lˣ) : Prop :=
  ∃ x : R, e x = single m u.toMul.val

theorem realized_zero (e : R →+* AddMonoidAlgebra L M) : Realized e 0 0 :=
  ⟨1,map_one e⟩

theorem realized_add {a b : M} {u v : Additive Lˣ}
    (hu : Realized e a u) (hv : Realized e b v) : Realized e (a+b) (u+v) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ⟨x*y,by rw [map_mul,hx,hy,single_mul_single]; rfl⟩

variable (h : Scalar.Extends K L e)

include h in
theorem scalar_smul (k : K) (y : R) :
    e (k • y) = algebraMap K L k • e y := by
  rw [Algebra.smul_def,map_mul,h.scalar,Algebra.smul_def]

include h in
theorem ratio {m : M} {u v : Additive Lˣ} (hu : Realized e m u) (hv : Realized e m v) :
    ∃ k : K, algebraMap K L k * v.toMul.val = u.toMul.val := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let c := u.toMul.val / v.toMul.val
  have he : e x = c • e y := by
    rw [hx,hy,smul_single',div_mul_cancel₀ _ v.toMul.ne_zero]
  have hs := congrArg (h.part p) he
  rw [h.part_apply,hp,one_smul,h.part_smul] at hs
  refine ⟨p c,?_⟩
  have ht := congrArg e hs.symm
  rw [scalar_smul h,hy,hx,smul_single'] at ht
  simpa only [coeff_single,Finsupp.single_eq_same] using
    congrArg (fun z : AddMonoidAlgebra L M => z.coeff m) ht

include h in
theorem generators (hl : ∀ m : M, ∃ x : R, ∃ c : L, c ≠ 0 ∧ e x = single m c) :
    ∃ t : M →+ Additive Lˣ, ∀ m, Realized e m (t m) := by
  have hh (m : M) : ∃ u, Realized e m u := by
    obtain ⟨x,c,hc,hx⟩ := hl m
    exact ⟨Additive.ofMul (Units.mk0 c hc),x,hx⟩
  refine multiplicative_choice (Realized e) (realized_zero e) realized_add hh ?_
  intro a b u v huv hv
  obtain ⟨w,hw⟩ := hh a
  obtain ⟨k,hk⟩ := ratio h huv (realized_add hw hv)
  change algebraMap K L k * (w.toMul.val * v.toMul.val) = u.toMul.val * v.toMul.val at hk
  rw [← mul_assoc] at hk
  obtain ⟨x,hx⟩ := hw
  exact ⟨k • x,by rw [scalar_smul h,hx,smul_single',mul_right_cancel₀ v.toMul.ne_zero hk]⟩

end
end PhaseTwo.MonoidForm
