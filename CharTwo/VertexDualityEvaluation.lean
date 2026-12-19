import CharTwo.VertexDualityWeighted

/-!
# Graded evaluation and change of coefficients
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    (W : IndexedAlgebra K R ℤ) (e : ι → ℕ)
    {S : Type} [CommRing S] [Algebra K S] (V : IndexedAlgebra K S ℤ)

theorem power {a : S} {d : ℕ} (ha : a ∈ V.space d) (n : ℕ) :
    a^n ∈ V.space ((d*n : ℕ) : ℤ) := by
  induction n with
  | zero => rw [pow_zero,mul_zero,Nat.cast_zero]; exact V.one
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.cast_add]
    exact V.mul ih ha

theorem product {x : ι → S} (hx : ∀ i, x i ∈ V.space (e i)) (a : ι →₀ ℕ) :
    (a.prod fun i n => x i ^ n) ∈ V.space (wt e a) := by
  classical
  change (∏ i ∈ a.support, x i ^ a i) ∈ V.space ((∑ i ∈ a.support, e i * a i : ℕ) : ℤ)
  generalize a.support = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,Nat.cast_zero]; exact V.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Nat.cast_add]
    exact V.mul (power V (hx i) _) ih

theorem evaluate {f : MvPolynomial ι R} {j : ℤ} (h : f ∈ (weighted W e).space j)
    {c : R →+* S} {x : ι → S} (hc : ∀ i a, a ∈ W.space i → c a ∈ V.space i)
    (hx : ∀ i, x i ∈ V.space (e i)) : eval₂Hom c x f ∈ V.space j := by
  rw [f.as_sum,map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [eval₂Hom_monomial]
  have he := V.mul (hc _ _ (h a)) (product e V hx a)
  rw [sub_add_cancel] at he
  exact he

theorem graded_map {f : MvPolynomial ι R} {j : ℤ} (h : f ∈ (weighted W e).space j)
    (F : MvPolynomial ι R →+* S) (hc : ∀ i a, a ∈ W.space i → F (C a) ∈ V.space i)
    (hx : ∀ i, F (X i) ∈ V.space (e i)) : F f ∈ V.space j := by
  have he : eval₂Hom (F.comp C) (fun i => F (X i)) = F :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => eval₂Hom_X' _ _ i)
  rw [← he]
  exact evaluate W e V h hc hx

theorem graded_aeval {f : MvPolynomial ι R} {j : ℤ} (h : f ∈ (weighted W e).space j)
    {x : ι → R} (hx : ∀ i, x i ∈ W.space (e i)) : aeval x f ∈ W.space j := by
  apply graded_map W e W h (aeval x).toRingHom
  · intro i a ha
    change aeval x (C a) ∈ W.space i
    rw [aeval_C]
    exact ha
  intro i
  change aeval x (X i) ∈ _
  rw [aeval_X]
  exact hx i

end
end CharTwo.Canonical.Ambient
