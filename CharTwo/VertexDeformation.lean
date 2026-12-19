import CharTwo.VertexSplit
import CharTwo.VertexCurve

/-!
# Polynomial deformation of the multiplication

For t nonzero conjugate the product of R by the height scaling. On
vectors of pure heights n and m its component in height i is multiplied
by t^(n+m−i). Thus the product at the origin is exactly that of C.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Split

open Free
open scoped Classical
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    (A : Split K HC HR)

/-- The bilinear product conjugated by a vector-space isomorphism. -/
def conjugate (e : C ≃ₗ[K] R) : C →ₗ[K] C →ₗ[K] C :=
  LinearMap.mk₂ K (fun x y => e.symm (e x * e y))
    (fun _ _ _ => by rw [map_add,add_mul,map_add])
    (fun _ _ _ => by rw [map_smul,smul_mul_assoc,map_smul])
    (fun _ _ _ => by rw [map_add,mul_add,map_add])
    (fun _ _ _ => by rw [map_smul,mul_smul_comm,map_smul])

def deform (t : K) : C →ₗ[K] C →ₗ[K] C :=
  if ht : t = 0 then LinearMap.mul K C else conjugate (A.fiber ht)

theorem deform_zero (x y : C) : A.deform 0 x y = x*y := by
  rw [deform,dite_eq_left rfl]
  rfl

theorem deform_ne {t : K} (ht : t ≠ 0) (x y : C) :
    A.deform t x y = (A.fiber ht).symm (A.fiber ht x * A.fiber ht y) := by
  rw [deform,dite_eq_right ht]
  rfl

theorem deform_pure {n m : ℕ} {x y : C} (hx : A.proj n x = x) (hy : A.proj m y = y)
    (t : K) :
    A.deform t x y = ∑ i ∈ Finset.range (n+m+1),
      t^(n+m-i) • A.proj i (A.lift.symm (A.lift x * A.lift y)) := by
  by_cases ht : t = 0
  · subst t
    rw [A.deform_zero,Finset.sum_eq_single (n+m)]
    · rw [Nat.sub_self,pow_zero,one_smul,A.leading hx hy _ le_rfl,ite_eq_left rfl]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [zero_pow (by omega),zero_smul]
    exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  rw [A.deform_ne ht,A.fiber_symm,A.fiber_apply,A.fiber_apply,
    A.scale_pure hx,A.scale_pure hy,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,← pow_add,map_smul,map_smul]
  apply A.ext
  intro i
  rw [map_smul,A.proj_scale,smul_smul,map_sum]
  simp only [map_smul,A.orthogonal,smul_ite,smul_zero,Finset.sum_ite_eq]
  by_cases hi : i ∈ Finset.range (n+m+1)
  · rw [ite_eq_left hi,inv_pow,← pow_sub₀ _ ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [ite_eq_right hi]
  rw [Finset.mem_range] at hi
  rw [A.leading hx hy i (by omega),ite_eq_right (by omega),smul_zero]

theorem curve_pure {n m : ℕ} {x y : C} (hx : A.proj n x = x) (hy : A.proj m y = y) :
    Curve K C (fun t => A.deform t x y) := by
  simp only [A.deform_pure hx hy]
  exact Curve.sum (f := fun i t => t^(n+m-i) • A.proj i (A.lift.symm (A.lift x * A.lift y)))
    _ (fun i _ => Curve.shift _ (Curve.const _))

theorem curve_const (x y : C) : Curve K C (fun t => A.deform t x y) := by
  obtain ⟨S,hS⟩ := A.decompose x
  obtain ⟨T,hT⟩ := A.decompose y
  rw [← hS,← hT]
  simp only [map_sum,LinearMap.sum_apply]
  exact Curve.sum (f := fun j t => ∑ i ∈ S, A.deform t (A.proj i x) (A.proj j y))
    T (fun j _ => Curve.sum (f := fun i t => A.deform t (A.proj i x) (A.proj j y))
      S (fun i _ => A.curve_pure (A.pure i x) (A.pure j y)))

theorem curve_mul (x : C) {f : K → C} (hf : Curve K C f) :
    Curve K C (fun t => A.deform t x (f t)) := by
  induction hf with
  | const y => exact A.curve_const x y
  | add _ _ ih ig =>
    simp only [map_add]
    exact ih.add ig
  | shift n _ ih =>
    simp only [map_smul]
    exact Curve.shift n ih

variable {σ B : Type}

/-- A word in the parameters and one module generator, in the varying
multiplication on the fixed vector space C. -/
def value (r : σ → C) (g : B → C) (k : Key σ B) (t : K) : C :=
  if ht : t = 0 then word r g k
  else (A.fiber ht).symm (word (A.fiber ht ∘ r) (A.fiber ht ∘ g) k)

theorem value_zero (r : σ → C) (g : B → C) (k : Key σ B) :
    A.value r g k 0 = word r g k := dite_eq_left rfl

theorem value_ne (r : σ → C) (g : B → C) (k : Key σ B) {t : K} (ht : t ≠ 0) :
    A.fiber ht (A.value r g k t) = word (A.fiber ht ∘ r) (A.fiber ht ∘ g) k := by
  rw [value,dite_eq_right ht,LinearEquiv.apply_symm_apply]

theorem value_gen (r : σ → C) (g : B → C) (b : B) :
    A.value r g (b,0) = fun _ => g b := by
  funext t
  by_cases ht : t = 0
  · rw [ht,A.value_zero,word_zero]
  apply (A.fiber ht).injective
  rw [A.value_ne _ _ _ ht,word_zero]
  rfl

theorem value_succ (r : σ → C) (g : B → C) (b : B) (a : σ →₀ ℕ) (i : σ) :
    A.value r g (b,Finsupp.single i 1+a) = fun t => A.deform t (r i) (A.value r g (b,a) t) := by
  funext t
  by_cases ht : t = 0
  · rw [ht,A.value_zero,word_succ,A.deform_zero,A.value_zero]
  apply (A.fiber ht).injective
  rw [A.value_ne _ _ _ ht,word_succ,A.deform_ne ht,LinearEquiv.apply_symm_apply,A.value_ne _ _ _ ht]
  rfl

theorem curve_value (r : σ → C) (g : B → C) (k : Key σ B) :
    Curve K C (A.value r g k) := by
  obtain ⟨b,a⟩ := k
  induction a using Finsupp.induction with
  | zero => rw [A.value_gen];exact Curve.const _
  | single_add i n a _ _ ih =>
    clear * - A r g b a i n ih
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [add_comm n 1,Finsupp.single_add,add_assoc,A.value_succ]
      exact A.curve_mul _ h

/-- All words in any fixed finite set remain independent after one
common nonzero specialization. -/
theorem specialize [Infinite K] {I : Type} [Fintype I] {r : σ → C} {g : B → C}
    (k : I → Key σ B) (hi : LinearIndependent K (word r g ∘ k)) :
    ∃ t : K, ∃ ht : t ≠ 0,
      LinearIndependent K (word (A.fiber ht ∘ r) (A.fiber ht ∘ g) ∘ k) := by
  let f : K → I → C := fun t i => A.value r g (k i) t
  have h0 : f 0 = word r g ∘ k := funext fun i => A.value_zero _ _ _
  obtain ⟨t,ht,hf⟩ := Curve.independent (f := f)
    (fun i => A.curve_value _ _ _) (by rw [h0];exact hi)
  have he : (A.fiber ht).toLinearMap ∘ f t = word (A.fiber ht ∘ r) (A.fiber ht ∘ g) ∘ k :=
    funext fun i => A.value_ne _ _ _ ht
  exact ⟨t,ht,he ▸ hf.map' (A.fiber ht).toLinearMap (LinearMap.ker_eq_bot.mpr (A.fiber ht).injective)⟩

end CharTwo.Vertex.Transfer.Split
