import CharTwo.VertexCharacters
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Cancelling an orbit ideal in a radical membership test

A square of each generator of J, multiplied by e, belongs to I J².
At any point of V(I) where e is nonzero this forces a power of J to
equal that power times the maximal ideal. Nakayama's lemma contradicts
a nonzero element of J in a domain. This argument also applies at points
of V(J), where evaluation followed by cancellation would fail.
-/
namespace PhaseTwo.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {R : Type} [CommRing R] {I J U V : Ideal R}

theorem power_inclusion (h : U ≤ J) (n : ℕ) : U^n ≤ J^n := by
  induction n with
  | zero => simp only [pow_zero,le_refl]
  | succ n ih => rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h

theorem extend_power (h : U ≤ J) {n : ℕ} (hp : U^n ≤ I*J^n) (k : ℕ) (hk : n ≤ k) :
    U^k ≤ I*J^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add,← mul_assoc]
  exact Ideal.mul_mono hp (power_inclusion h l)

theorem sup_power (hU : U ≤ J) (hV : V ≤ J) {n m : ℕ}
    (hn : U^n ≤ I*J^n) (hm : V^m ≤ I*J^m) :
    (U ⊔ V)^(n+m) ≤ I*J^(n+m) := by
  rw [← Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
  refine Finset.sup_le fun k hk => Ideal.mul_le_left.trans ?_
  have hkn : k ≤ n+m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : I * J^k * J^(n+m-k) = I * J^(n+m) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hkn]
  by_cases hp : n ≤ k
  · exact (Ideal.mul_mono (extend_power hU hn k hp)
      (power_inclusion hV (n+m-k))).trans_eq he
  rw [← he,mul_comm I (J^k),mul_assoc]
  exact Ideal.mul_mono (power_inclusion hU k) (extend_power hV hm _ (by omega))

theorem finite_power (s : Finset R) (hs : ∀ x ∈ s, x ∈ J)
    (he : ∀ x ∈ s, x^2 ∈ I*J^2) : ∃ n : ℕ, Ideal.span (s : Set R)^n ≤ I*J^n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,?_⟩
    rw [Finset.coe_empty,Ideal.span_empty,pow_one]
    exact bot_le
  | @insert x s hx ih =>
    have hsub (y : R) (hy : y ∈ s) := hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨n,hn⟩ := ih hsub (fun y hy => he y (Finset.mem_insert_of_mem hy))
    refine ⟨2+n,?_⟩
    rw [Finset.coe_insert,Ideal.span_insert]
    apply sup_power ((Ideal.span_singleton_le_iff_mem J).mpr (hs x (Finset.mem_insert_self ..)))
      (Ideal.span_le.mpr (fun y hy => hsub y hy)) _ hn
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
    exact he x (Finset.mem_insert_self ..)

theorem cancel_at [IsDomain R] [IsNoetherianRing R] (T : Set R)
    {v : R} (hv : v ∈ T) (hne : v ≠ 0) (hI : I ≠ ⊤)
    (he : ∀ x ∈ T, x^2 ∈ I*(Ideal.span T)^2) : False := by
  obtain ⟨s,hs,hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) T).mp
    (Ideal.fg_of_isNoetherianRing (Ideal.span T))
  obtain ⟨n,hn⟩ := finite_power (J := Ideal.span T) s (fun _ hx => Ideal.subset_span (hs hx))
    (fun x hx => he x (hs hx))
  change Ideal.span T = Ideal.span (s : Set R) at hs'
  rw [← hs'] at hn
  obtain ⟨a,ha,h⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I _
    (Ideal.fg_of_isNoetherianRing _) hn
  have ha1 : a = 1 := mul_right_cancel₀ (pow_ne_zero n hne)
    ((h _ (Ideal.pow_mem_pow (Ideal.subset_span hv) n)).trans (one_mul _).symm)
  exact hI ((I.eq_top_iff_one).mpr (ha1 ▸ ha))

theorem cancel_ideal (K : Type) [Field K] [IsAlgClosed K] [Algebra K R]
    [Algebra.FiniteType K R] [IsDomain R] (T : Set R)
    {v : R} (hv : v ∈ T) (hne : v ≠ 0) {e : R}
    (he : ∀ x ∈ T, e*x^2 ∈ I*(Ideal.span T)^2) : e ∈ I.radical := by
  let := Algebra.FiniteType.isNoetherianRing K R
  apply (CharTwo.Vertex.vanishes_iff_radical K I e).mp
  intro f hf
  by_contra h0
  let m := RingHom.ker f
  apply cancel_at T hv hne (show m ≠ ⊤ from RingHom.ker_ne_top _)
  intro x hx
  let J := Ideal.span T
  have h₁ : e*x^2 ∈ m*J^2 := Ideal.mul_mono hf le_rfl (he x hx)
  have h₂ : e - algebraMap K R (f e) ∈ m := by
    change f (e - algebraMap K R (f e)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have h₃ := (m*J^2).sub_mem h₁
    (Ideal.mul_mem_mul h₂ (Ideal.pow_mem_pow (Ideal.subset_span hx) 2))
  rw [sub_mul,sub_sub_cancel] at h₃
  have hm := (m*J^2).mul_mem_left (algebraMap K R (f e)⁻¹) h₃
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h0,map_one,one_mul] at hm

end
end PhaseTwo.Trace
