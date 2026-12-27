import CharTwo.SymbolRegular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# A uniform exponent for the unipotent elements on points

The translates of each algebra generator span a finite-dimensional
space. A nilpotent endomorphism kills such a space after at most its
dimension in steps. This gives a common power of two killing all
elements of two-power order, even without a chosen embedding in GL.
-/

noncomputable section
namespace CharTwo.Vertex

open AffineGroup Algebra.TensorProduct
set_option autoImplicit false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem nilpotent_dim {f : Module.End K V} (h : ∃ k : ℕ, f^k = 0) (n : ℕ)
    (M : Submodule K V) [Module.Finite K M] (hf : M.map f ≤ M) (hn : Module.finrank K M ≤ n)
    (x : V) (hx : x ∈ M) : (f^n) x = 0 := by
  induction n generalizing M x with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn),Submodule.mem_bot] at hx
    rw [hx,map_zero]
  | succ n ih =>
    rcases hf.eq_or_lt with he | hl
    · obtain ⟨k,hk⟩ := h
      have hsur (j : ℕ) (y : V) (hy : y ∈ M) : ∃ z ∈ M, (f^j) z = y := by
        induction j generalizing y with
        | zero => exact ⟨_,hy,by rw [pow_zero];rfl⟩
        | succ j hj =>
          obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp (show y ∈ M.map f by rw [he]; exact hy)
          obtain ⟨z,hz,rfl⟩ := hj u hu
          exact ⟨z,hz,by rw [pow_succ',mul_apply_eq_comp]⟩
      obtain ⟨z,_,rfl⟩ := hsur k x hx
      rw [hk,LinearMap.zero_apply,map_zero]
    have hm := Submodule.finrank_lt_finrank_of_lt hl
    rw [pow_succ,mul_apply_eq_comp]
    exact ih (M.map f) (Submodule.map_mono hf) (by omega) _ ⟨x,hx,rfl⟩

variable [CharP K 2]

include K in
theorem twice (x : V) : x+x = 0 := by
  have h := congrArg (fun c : K => c • x) (CharTwo.add_self_eq_zero (1 : K))
  simpa only [add_smul,one_smul,zero_smul] using h

theorem diff_power (f : Module.End K V) (n : ℕ) :
    (f+1)^(2^n : ℕ) = f^(2^n : ℕ)+1 := by
  induction n with
  | zero => rw [pow_zero,pow_one,pow_one]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,show ∀ a : Module.End K V, (a+1)^2 = a^2+1 from ?_]
    intro a
    rw [pow_two,add_mul,mul_add,one_mul,mul_one,add_assoc,← add_assoc a,twice (K := K),zero_add,pow_two]

variable {A : Type} [CommRing A] [Algebra K A] (G : AffineGroup K A)

omit [CharP K 2] in
def orbitSpan (G : AffineGroup K A) (a : A) : Submodule K A :=
  Submodule.span K (Set.range fun g => G.regularL g a)

omit [CharP K 2] in
theorem orbit_mem (a : A) : a ∈ orbitSpan G a := by
  apply Submodule.subset_span
  exact ⟨1,by dsimp only;rw [map_one];rfl⟩

omit [CharP K 2] in
theorem orbit_finite (a : A) : Module.Finite K (orbitSpan G a) := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ a)
  let T := Prod.snd '' (S : Set (A × A))
  have hT := Module.Finite.span_of_finite K (show T.Finite from S.finite_toSet.image _)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span K T)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change ((base A g)⁻¹ * G.generic).eval a ∈ _
  rw [← base_inv,Point.mul_eval,hS,map_sum]
  apply Submodule.sum_mem
  rintro ⟨x,y⟩ h
  rw [productMap_apply_tmul]
  change algebraMap K A (g⁻¹.eval x) * y ∈ _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x,y),h,rfl⟩)

omit [CharP K 2] in
theorem orbit_stable (a : A) (g : G.Point K) :
    (orbitSpan G a).map (G.regularL g + 1) ≤ orbitSpan G a := by
  unfold orbitSpan
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
  rw [LinearMap.add_apply,one_apply_eq_self,← mul_apply_eq_comp,← map_mul]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_,rfl⟩) (Submodule.subset_span ⟨_,rfl⟩)

theorem unipotent_on (g : G.Point K) (h : ∃ k : ℕ, g^(2^k : ℕ) = 1)
    (a : A) (n : ℕ) (hn : Module.finrank K (orbitSpan G a) ≤ n) :
    (g^(2^n : ℕ)).eval a = G.ε a := by
  have hz : ∃ k : ℕ, (G.regularL g⁻¹ + 1)^k = 0 := by
    obtain ⟨k,hk⟩ := h
    refine ⟨2^k,?_⟩
    rw [diff_power,← map_pow,inv_pow,hk,inv_one,map_one,twice (K := K)]
  let := orbit_finite G a
  have he := nilpotent_dim hz (2^n) _ (orbit_stable G a g⁻¹)
    (hn.trans Nat.lt_two_pow_self.le) a (orbit_mem G a)
  rw [diff_power,← map_pow,inv_pow,LinearMap.add_apply,one_apply_eq_self] at he
  have ht : G.regularL (g^(2^n : ℕ))⁻¹ a = a :=
    add_right_cancel (he.trans (twice (K := K) a).symm)
  have hp := congrArg (fun z => G.regular z 1) ht
  rwa [G.regular_left,inv_inv,mul_one,G.regular_one] at hp

theorem unipotent_exponent [Algebra.FiniteType K A] :
    ∃ n : ℕ, ∀ g : G.Point K, (∃ k : ℕ, g^(2^k : ℕ) = 1) → g^(2^n : ℕ) = 1 := by
  classical
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  refine ⟨S.sup (fun a => Module.finrank K (orbitSpan G a)),fun g h => ?_⟩
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top hS
  intro a ha
  exact unipotent_on G g h a _ (Finset.le_sup (f := fun a => Module.finrank K (orbitSpan G a)) ha)

end CharTwo.Vertex
