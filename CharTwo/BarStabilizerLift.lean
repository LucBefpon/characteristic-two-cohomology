import CharTwo.BarStabilizerChart

/-!
# Points over a square-zero thickening

A lift of a constant point differs from it by a tangent vector with
coefficients in the square-zero kernel. Conversely every such vector
defines a lift. The finite sums here do not require the kernel itself
to be finite dimensional.
-/

namespace CharTwo.Stabilizer
noncomputable section
set_option autoImplicit false

variable {K B R S ι : Type} [Field K] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def constant (R : Type) [CommRing R] [Algebra K R] (z : B →ₐ[K] K) : B →ₐ[K] R :=
  (Algebra.ofId K R).comp z

theorem constant_apply (z : B →ₐ[K] K) (b : B) :
    constant R z b = algebraMap K R (z b) := rfl

theorem constant_comp (p : R →ₐ[K] S) (z : B →ₐ[K] K) :
    p.comp (constant R z) = constant S z :=
  AlgHom.ext fun b => p.commutes (z b)

variable {z : B →ₐ[K] K} {p : R →ₐ[K] S}

def deviation (z : B →ₐ[K] K) (f : B →ₐ[K] R) : B →ₗ[K] R :=
  f.toLinearMap - (constant R z).toLinearMap

theorem deviation_apply (f : B →ₐ[K] R) (b : B) :
    deviation z f b = f b - constant R z b := rfl

theorem deviation_zero {f : B →ₐ[K] R} (hf : p.comp f = constant S z) (b : B) :
    p (deviation z f b) = 0 := by
  rw [deviation_apply, map_sub, ← AlgHom.comp_apply, hf,
    ← AlgHom.comp_apply p (constant R z), constant_comp, sub_self]

theorem tangent_deviation (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {f : B →ₐ[K] R} (hf : p.comp f = constant S z) : Tangent z (deviation z f) := by
  intro a b
  have he := hs _ _ (deviation_zero hf a) (deviation_zero hf b)
  calc
    _ = z a • deviation z f b + z b • deviation z f a + deviation z f a * deviation z f b := by
      simp only [deviation_apply, map_mul, Algebra.smul_def, constant_apply]
      ring
    _ = _ := by rw [he, add_zero]

theorem Determines.eq {x : ι → B} (h : Determines z x)
    (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {f g : B →ₐ[K] R} (hf : p.comp f = constant S z) (hg : p.comp g = constant S z)
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have ht : Tangent z (deviation z f - deviation z g) := by
    intro a b
    simp only [LinearMap.sub_apply, tangent_deviation hs hf a b, tangent_deviation hs hg a b,
      smul_sub]
    abel
  have hx : deviation z f - deviation z g = 0 := by
    apply h R _ ht
    intro i
    rw [LinearMap.sub_apply, deviation_apply, deviation_apply, he, sub_self]
  apply AlgHom.ext
  intro b
  have hh := DFunLike.congr_fun (sub_eq_zero.mp hx) b
  rw [deviation_apply, deviation_apply] at hh
  exact sub_left_inj.mp hh

variable {d : B →ₗ[K] R}

/-- Add a tangent vector in the kernel to a constant point. -/
def perturb (hd : Tangent z d) (p : R →ₐ[K] S)
    (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0) (hp : ∀ b, p (d b) = 0) : B →ₐ[K] R where
  toFun b := constant R z b + d b
  map_zero' := by rw [map_zero, map_zero, add_zero]
  map_one' := by rw [map_one (constant R z), hd.one, add_zero]
  map_add' a b := by rw [map_add, map_add, add_add_add_comm]
  map_mul' a b := by
    rw [map_mul (constant R z), hd, add_mul, mul_add, mul_add, hs _ _ (hp a) (hp b)]
    simp only [constant_apply, Algebra.smul_def]
    ring
  commutes' c := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := B), map_smul, hd.one,
      smul_zero, add_zero]

theorem perturb_apply (hd : Tangent z d) (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    (hp : ∀ b, p (d b) = 0) (b : B) :
    perturb hd p hs hp b = constant R z b + d b := rfl

theorem perturb_comp (hd : Tangent z d) (hs : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    (hp : ∀ b, p (d b) = 0) : p.comp (perturb hd p hs hp) = constant S z := by
  apply AlgHom.ext
  intro b
  rw [AlgHom.comp_apply, perturb_apply, map_add, hp, add_zero, ← AlgHom.comp_apply,
    constant_comp]

variable [Fintype ι]

def combine (v : ι → B →ₗ[K] K) (c : ι → R) : B →ₗ[K] R where
  toFun b := ∑ i, v i b • c i
  map_add' a b := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem combine_apply (v : ι → B →ₗ[K] K) (c : ι → R) (b : B) :
    combine v c b = ∑ i, v i b • c i := rfl

theorem combine_zero (v : ι → B →ₗ[K] K) {c : ι → R} (hc : ∀ i, p (c i) = 0) (b : B) :
    p (combine v c b) = 0 := by
  simp only [combine_apply, map_sum, map_smul, hc, smul_zero, Finset.sum_const_zero]

theorem tangent_combine {v : ι → B →ₗ[K] K} (hv : ∀ i, Tangent z (v i)) (c : ι → R) :
    Tangent z (combine v c) := by
  intro a b
  simp only [combine_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv i, add_smul, smul_assoc, smul_assoc]

end

end CharTwo.Stabilizer
