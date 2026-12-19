import CharTwo.PolarFinite
import CharTwo.SymbolWeylFinite
import CharTwo.VertexCharacters

/-!
# A finiteness criterion from torus covariance and values on root axes

The pointwise transformation rule determines the weight of each
monomial. Its restriction to a single axis determines the coefficient
of the pure power. The separating weight then gives a finite spanning
family for the entire polynomial algebra.
-/
namespace CharTwo.Polar
open MvPolynomial CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K ι : Type} [Field K] [Fintype ι] {r : ℕ}
  (a : ι → Lattice r) (t : TorusPoints K r)
local notation "R" => MvPolynomial ι K

def rescale : R →ₐ[K] R := aeval fun i => C (character (a i) t : K) * X i

def act (z : ι → K) (i : ι) : K := (character (a i) t : K) * z i

theorem weight_add (u v : ι →₀ ℕ) : weight a (u+v) = weight a u + weight a v := by
  simp only [weight,Finsupp.add_apply,Nat.cast_add,add_smul,Finset.sum_add_distrib]

theorem rescale_monomial (u : ι →₀ ℕ) (c : K) :
    rescale a t (monomial u c) = C (character (weight a u) t : K) * monomial u c := by
  classical
  induction u using Finsupp.induction₂ with
  | zero =>
    have hz : weight a 0 = 0 := by simp [weight]
    rw [hz,character_zero,Units.val_one,map_one,one_mul,monomial_zero']
    exact aeval_C _ _
  | add_single i k u _ _ ih =>
    rw [weight_add,weight_single,character_add,character_smul,zpow_natCast,Units.val_mul,
      Units.val_pow_eq_pow_val,map_mul,map_pow,monomial_add_single,map_mul,map_pow,ih]
    have h : rescale a t (X i) = C (character (a i) t : K) * X i := aeval_X _ _
    rw [h,mul_pow]
    ring

theorem rescale_coeff (p : R) (u : ι →₀ ℕ) :
    (rescale a t p).coeff u = (character (weight a u) t : K) * p.coeff u := by
  classical
  conv_lhs => rw [as_sum p,map_sum,coeff_sum]
  rw [Finset.sum_eq_single u]
  · rw [rescale_monomial,coeff_C_mul,coeff_monomial,ite_eq_left rfl]
  · intro v _ hv
    rw [rescale_monomial,coeff_C_mul,coeff_monomial,ite_eq_right hv,mul_zero]
  · intro hu
    rw [notMem_support_iff.mp hu,map_zero,map_zero]
    rfl

omit [Fintype ι] in
theorem rescale_at (z : ι → K) (p : R) :
    aeval z (rescale a t p) = aeval (act a t z) p := by
  have he : (aeval z).comp (rescale a t) = aeval (act a t z) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,rescale,aeval_X,map_mul,aeval_C,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun he p

variable [IsAlgClosed K]
theorem polynomial_ext {p q : R} (h : ∀ z : ι → K, aeval z p = aeval z q) : p = q := by
  have hz : p-q ∈ (⊥ : Ideal R).radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro f _
    rw [aeval_unique f,map_sub,h,sub_self]
  rwa [Ideal.radical_bot_of_isReduced,Ideal.mem_bot,sub_eq_zero] at hz

def Covariant (a : ι → Lattice r) (v : Lattice r) (p : R) : Prop :=
  ∀ (t : TorusPoints K r) (z : ι → K), aeval (act a t z) p = (character v t : K) * aeval z p

variable {a} {i : ι} {n : ℕ} {u : ι →₀ ℕ} {v : Lattice r} {p : MvPolynomial ι K}

theorem Covariant.support (h : Covariant a v p) (hu : u ∈ p.support) : weight a u = v := by
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have he : rescale a t p = C (character v t : K) * p := by
    apply polynomial_ext
    intro z
    rw [rescale_at,h,map_mul,aeval_C,Algebra.algebraMap_self_apply]
  apply ht
  apply Units.ext
  apply mul_right_cancel₀ (mem_support_iff.mp hu)
  rw [← rescale_coeff,he,coeff_C_mul]

omit [Fintype ι] [IsAlgClosed K] in
theorem Covariant.sub_power (h : Covariant a ((n : ℤ) • a i) p) :
    Covariant a ((n : ℤ) • a i) (p - X i^n) := by
  intro t z
  rw [map_sub,map_sub,h,map_pow,map_pow,aeval_X,aeval_X,mul_sub,act,mul_pow,
    character_smul,zpow_natCast,Units.val_pow_eq_pow_val]

variable [DecidableEq ι] {h : Lattice r →ₗ[ℤ] ℤ}

def axis (K : Type) [Field K] (i : ι) (j : ι) : K := if j = i then 1 else 0

omit [IsAlgClosed K] in
theorem axis_vanish (D : Directions a h) (he : weight a u = (n : ℤ) • a i)
    (hu : u ≠ Finsupp.single i n) (c : K) :
    aeval (axis K i) (monomial u c) = 0 := by
  have hx : ∃ j, j ≠ i ∧ u j ≠ 0 := by
    by_contra! hn
    have hm : u = Finsupp.single i (u i) := by
      ext j
      by_cases hj : j = i
      · rw [hj,Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne hj,hn j hj]
    have hf := congrArg h ((congrArg (weight a) hm.symm).trans he)
    rw [weight_single,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hf
    have ht := mul_right_cancel₀ (D.pos i).ne' hf
    exact hu (hm.trans (congrArg _ (Int.ofNat_inj.mp ht)))
  obtain ⟨j,hj,hj'⟩ := hx
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [axis,ite_eq_right hj,zero_pow hj']),mul_zero]

theorem axis_absent (D : Directions a h) (hc : Covariant a ((n : ℤ) • a i) p)
    (hp : aeval (axis K i) p = 0) : Finsupp.single i n ∉ p.support := by
  intro hi
  rw [as_sum p,map_sum,Finset.sum_eq_single_of_mem _ hi] at hp
  · rw [aeval_monomial,Algebra.algebraMap_self_apply,
      Finsupp.prod_single_index (by rw [pow_zero]),axis,ite_eq_left rfl,one_pow,mul_one] at hp
    exact mem_support_iff.mp hi hp
  exact fun u hu hne => axis_vanish D (hc.support hu) hne _

theorem finite_of_axes (D : Directions a h) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (f : ι → MvPolynomial ι K) (hf : ∀ i, Covariant a ((m i : ℤ) • a i) (f i))
    (he : ∀ i, aeval (axis K i) (f i) = 1)
    (B : Subalgebra K (MvPolynomial ι K)) (hb : ∀ i, f i ∈ B) :
    Module.Finite B (MvPolynomial ι K) := by
  refine finite_triangular B _ D.positive m hm f hb (fun i u hu => ?_)
  have hn := axis_absent D (hf i).sub_power
    (by rw [map_sub,he,map_pow,aeval_X,axis,ite_eq_left rfl,one_pow,sub_self])
  exact D.lower ((hf i).sub_power.support hu) (fun e => hn (e ▸ hu))

end
end CharTwo.Polar
