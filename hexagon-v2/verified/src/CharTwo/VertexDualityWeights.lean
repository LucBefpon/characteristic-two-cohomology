import CharTwo.VertexDualityRelations

/-!
# Polynomial variables over a graded coefficient ring

An exponent vector has the sum of its component weights. Coefficients
themselves need not be scalars, and can have nonzero internal degree.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    (W : IndexedAlgebra K R ℤ) (e : ι → ℕ)

def wt (e : ι → ℕ) : (ι →₀ ℕ) →+ ℕ where
  toFun a := a.sum fun i n => e i * n
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun i => mul_zero (e i)) (fun i => mul_add (e i))

theorem wt_single (i : ι) (n : ℕ) : wt e (Finsupp.single i n) = e i * n :=
  Finsupp.sum_single_index (h := fun j n => e j * n) (mul_zero _)

theorem wt_const (a : ι →₀ ℕ) (d : ℕ) : wt (fun _ => d) a = d * Finsupp.degree a := by
  rw [Finsupp.degree_apply,Finset.mul_sum]
  rfl

def weighted : IndexedAlgebra K (MvPolynomial ι R) ℤ where
  space q := {
    carrier := {f | ∀ a, f.coeff a ∈ W.space (q - wt e a)}
    zero_mem' := fun _ => Submodule.zero_mem _
    add_mem' := fun {x y} hx hy a => by rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]; exact Submodule.add_mem _ (hx a) (hy a)
    smul_mem' := fun c f hf a => by rw [coeff_smul]; exact Submodule.smul_mem _ c (hf a) }
  one := by
    classical
    intro a
    rw [coeff_one]
    split
    · next h => subst a; rw [map_zero,Nat.cast_zero,sub_zero]; exact W.one
    exact Submodule.zero_mem _
  mul := by
    classical
    intro i j x y hx hy a
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun b hb => ?_
    have h := W.mul (hx b.1) (hy b.2)
    rw [← Finset.mem_antidiagonal.mp hb,map_add,Nat.cast_add]
    convert h using 2
    omega

theorem weighted_mem {p : ℤ} {f : MvPolynomial ι R} :
    f ∈ (weighted W e).space p ↔ ∀ a, f.coeff a ∈ W.space (p - wt e a) := Iff.rfl

theorem weighted_C {p : ℤ} {c : R} (hc : c ∈ W.space p) : C c ∈ (weighted W e).space p := by
  classical
  intro a
  rw [coeff_C]
  split
  · next h => subst a; rw [map_zero,Nat.cast_zero,sub_zero]; exact hc
  exact Submodule.zero_mem _

theorem weighted_X (i : ι) : X i ∈ (weighted W e).space (e i) := by
  classical
  intro a
  rw [coeff_X]
  split
  · next h => subst a; rw [wt_single,mul_one,sub_self]; exact W.one
  exact Submodule.zero_mem _

theorem weighted_relation {x : ι → R} (hx : ∀ i, x i ∈ W.space (e i)) (i : ι) :
    relation x i ∈ (weighted W e).space (e i) :=
  Submodule.sub_mem _ (weighted_X _ _ _) (weighted_C _ _ (hx i))

end
end CharTwo.Canonical.Ambient
