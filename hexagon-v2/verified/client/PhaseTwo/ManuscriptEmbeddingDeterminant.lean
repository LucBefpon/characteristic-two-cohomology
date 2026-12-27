import PhaseTwo.ManuscriptEmbeddingCanonical
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Integral dependence for a pair of finite fractional modules

The auxiliary orbit generators have squares in the product of the smaller
and larger modules. This gives a reduction without any Noetherian hypothesis
on the local subring, so the argument also works for pullbacks of local rings.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

section
variable {B : Type} [CommRing B] [Algebra B E] {V N : Submodule B E}

theorem pow_mono {U W : Submodule B E} (h : U ≤ W) (n : ℕ) : U^n ≤ W^n := by
  induction n with
  | zero => simp only [pow_zero,le_rfl]
  | succ n ih => rw [pow_succ,pow_succ]; exact mul_le_mul' ih h

theorem reduce_finite (hV : V ≤ N) (s : Finset E) (hs : ∀ x ∈ s, x ∈ N)
    (hsq : ∀ x ∈ s, x^2 ∈ V*N) :
    ∃ k : ℕ, (V ⊔ Submodule.span B (s : Set E))^(k+1) ≤ V*N^k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    let U := V ⊔ Submodule.span B (s : Set E)
    let L := Submodule.span B ({x} : Set E)
    have hU : U ≤ N := sup_le hV (Submodule.span_le.mpr fun _ hy => hs _ (Finset.mem_insert_of_mem hy))
    have hL : L ≤ N := (Submodule.span_singleton_le_iff_mem _ _).mpr (hs x (Finset.mem_insert_self ..))
    have h₁ : L*L ≤ V*N := by
      rw [show L = Submodule.span B ({x} : Set E) from rfl, Submodule.span_mul_span,
        Set.singleton_mul_singleton,Submodule.span_singleton_le_iff_mem,←sq]
      exact hsq x (Finset.mem_insert_self ..)
    have h₂ : (U ⊔ L)^2 ≤ U*N := by
      rw [sq,Submodule.sup_mul,Submodule.mul_sup L]
      exact sup_le (mul_le_mul' le_rfl (sup_le hU hL))
        (sup_le (by rw [mul_comm];exact mul_le_mul' le_rfl hL)
          (h₁.trans (mul_le_mul' le_sup_left le_rfl)))
    obtain ⟨k,hk⟩ := ih (fun _ hy => hs _ (Finset.mem_insert_of_mem hy))
      (fun _ hy => hsq _ (Finset.mem_insert_of_mem hy))
    refine ⟨k+(k+1),?_⟩
    rw [Finset.coe_insert,Submodule.span_insert,←sup_assoc,sup_right_comm,
      show k + (k+1)+1 = 2 * (k+1) by omega,pow_mul]
    apply (pow_mono h₂ (k+1)).trans
    rw [mul_pow,pow_add N k (k+1),←mul_assoc V]
    exact mul_le_mul' hk le_rfl

theorem reduction {D : Set E} (he : N = Submodule.span B D) (hV : V ≤ N) (fg : N.FG)
    (hsq : ∀ x ∈ D, x^2 ∈ V*N) : ∃ k : ℕ, N^(k+1) ≤ V*N^k := by
  obtain ⟨s,hs,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B) D).mp (he ▸ fg)
  obtain ⟨k,hk⟩ := reduce_finite hV s (fun x hx => by rw [he];exact Submodule.subset_span (hs hx))
    (fun x hx => hsq x (hs hx))
  rw [←h,←he,sup_eq_right.mpr hV] at hk
  exact ⟨k,hk⟩

theorem reduce_action {I : Ideal B} {t : E} (act : ∀ y ∈ V, t*y ∈ I • N)
    {k : ℕ} (hk : N^(k+1) ≤ V*N^k) : ∀ y ∈ N^(k+1), t*y ∈ I • N^(k+1) := by
  have h : Submodule.span B {t} * V ≤ I • N := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_span_singleton_mul.mp hx
    exact act u hu
  have h' : Submodule.span B {t} * N^(k+1) ≤ I • N^(k+1) := by
    apply (mul_le_mul' le_rfl hk).trans
    rw [←mul_assoc]
    apply (mul_le_mul' h le_rfl).trans
    rw [pow_succ' N]
    exact le_of_eq (Submodule.smul_assoc I N (N^k))
  exact fun _ hy => h' (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hy)
end

theorem local_cancel {T : Subalgebra K E} (I : Ideal T)
    (unit : ∀ a : T, a ∉ I → IsUnit a)
    (normal : ∀ x : E, IsIntegral T x → x ∈ T) {N : Submodule T E}
    (fg : N.FG) {v : E} (hv : v ∈ N) (hne : v ≠ 0) {x : E}
    (act : ∀ y ∈ N, x^2*y ∈ I • N) : ∃ hx : x ∈ T, (⟨x,hx⟩ : T) ∈ I := by
  have h₀ : N ≠ ⊥ := fun h => hne ((N.eq_bot_iff.mp h) _ hv)
  have h₁ : I • N ≤ N := Submodule.smul_le.mpr fun a _ _ hn => N.smul_mem a hn
  have hx := normal x (IsIntegral.of_pow (n := 2) (by decide)
    (isIntegral_of_smul_mem_submodule N h₀ fg (x^2) fun _ hy => h₁ (act _ hy)))
  refine ⟨hx,?_⟩
  by_contra h
  obtain ⟨u,hu⟩ := (unit ⟨x,hx⟩ h).pow 2
  have h₂ : N ≤ I • N := by
    intro y hy
    have hh : (u : T) • y ∈ I • N := by
      rw [hu,Algebra.smul_def,map_pow]
      exact act y hy
    simpa only [←mul_smul,Units.inv_mul,one_smul] using (I • N).smul_mem (↑u⁻¹ : T) hh
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N fg h₂
  have he : a = 1 := by
    apply Subtype.ext
    exact mul_right_cancel₀ hne ((ha' _ hv).trans (one_mul _).symm)
  exact h ((I.eq_top_iff_one.mpr (he ▸ ha) : I = ⊤).symm ▸ Submodule.mem_top)

end
end PhaseTwo.ManuscriptEmbedding
