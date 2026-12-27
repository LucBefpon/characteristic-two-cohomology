import PhaseTwo.ManuscriptEmbeddingCharts
import PhaseTwo.ManuscriptEmbeddingMinimal

/-!
# Removing poles supported on a compatibly split ideal

If t is in the radical of the denominator ideal, then t to a
sufficiently high power clears the denominator. After applying the
iterated splitting, multiplication preserves a finite module, which
gives regularity by integral closedness.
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

def iter (D : E →+ E) : ℕ → E →+ E
  | 0 => AddMonoidHom.id E
  | n+1 => D.comp (iter D n)

variable {D : E →+ E} {T : Subalgebra K E} {x : E}

theorem iter_linear (h : FLinear 1 D) (n : ℕ) : FLinear n (iter D n) := by
  induction n with
  | zero => intro x y; simp [iter]
  | succ n ih => rw [iter,Nat.add_comm n 1]; exact h.comp ih

theorem iter_one (h : D 1 = 1) (n : ℕ) : iter D n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,AddMonoidHom.comp_apply,ih,h]

theorem iter_mem {I : Set E} (h : ∀ a ∈ I, D a ∈ I) (n : ℕ) (hx : x ∈ I) :
    iter D n x ∈ I := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ ih

variable [IsNoetherianRing T] [IsFractionRing T E]

theorem denom_nonzero (T : Subalgebra K E) [IsFractionRing T E] (x : E) :
    denominators T x ≠ ⊥ := by
  obtain ⟨a,b,hb,he⟩ := Jacobson.clear_square T x
  intro h₀
  apply pow_ne_zero 2 hb
  apply (denominators T x).eq_bot_iff.mp h₀
  change algebraMap T E (b^2)*x ∈ T
  rw [mul_comm,he]
  exact a.property

variable [IsIntegrallyClosed T]

theorem denom_minimal {P : Ideal T} (h : P ∈ (denominators T x).minimalPrimes) : Divisor P := by
  obtain ⟨a,ha⟩ := witness h
  have he : P = denominators T (a*x) := by
    rw [ha]
    exact Ideal.ext fun b => by
      change (b : E)*(a : E)*x ∈ T ↔ (b : E)*((a : E)*x) ∈ T
      rw [mul_assoc]
  have hn : (a : E)*x ∉ T := by
    intro hx
    apply h.1.1.ne_top
    rw [he,Ideal.eq_top_iff_one]
    change (1 : E)*((a : E)*x) ∈ T
    rwa [one_mul]
  exact ⟨h.1.1,he.symm ▸ denom_nonzero T _,fun Q hq hq' hle => by
    rw [he] at hle ⊢; exact preserves_prime hq hq' hn hle⟩

theorem remove_poles (hd : FLinear 1 D)
    (h : ∀ a ∈ idealSet (denominators T x).radical, D a ∈ idealSet (denominators T x).radical) :
    ∃ n : ℕ, ∀ e ≥ n, ∀ a ∈ T, iter D e (a*x) ∈ T := by
  let I := (denominators T x).radical
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing _
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg _ hfg
  refine ⟨n,fun e he a ha => ?_⟩
  have he' : n < 2^e := lt_of_le_of_lt he (Nat.lt_two_pow_self)
  let M := Submodule.map (Algebra.linearMap T E) I
  have hm : M ≠ ⊥ := by
    intro hz
    apply denom_nonzero T x
    refine (denominators T x).eq_bot_iff.mpr fun b hb => ?_
    exact Subtype.ext (show (b : E) = 0 from M.eq_bot_iff.mp hz _ ⟨b,Ideal.le_radical hb,rfl⟩)
  apply integral_mem
  refine isIntegral_of_smul_mem_submodule M hm (Submodule.FG.map _ hfg) _ ?_
  rintro _ ⟨b,hb,rfl⟩
  change iter D e (a*x) * (b : E) ∈ M
  have h₁ : b^(2^e-1) ∈ denominators T x :=
    hn (Ideal.pow_le_pow_right (show n ≤ 2^e-1 by omega) (Ideal.pow_mem_pow hb _))
  have h₂ : (b : E)^(2^e-1)*x ∈ T := h₁
  have h₃ : (b : E)^(2^e)*(a*x) ∈ idealSet I := by
    rw [show (2:ℕ)^e = 2^e-1+1 by omega,pow_succ,mul_comm _ (b : E),mul_assoc,mul_left_comm _ a]
    let c : T := ⟨_,T.mul_mem ha h₂⟩
    exact ⟨T.mul_mem b.property c.property,I.mul_mem_right c hb⟩
  have h₄ := iter_mem h e h₃
  rw [iter_linear hd,mul_comm] at h₄
  exact ⟨⟨_,h₄.choose⟩,h₄.choose_spec,rfl⟩

end
end PhaseTwo.ManuscriptEmbedding
