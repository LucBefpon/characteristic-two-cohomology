import CharTwo.VertexFreeCoordinates

/-!
# Division by a parameter power on a free graded algebra

The operator on the polynomial basis is a linear left inverse to
multiplication by the power. It commutes with all other parameters and
lowers the degree by the degree of the removed factor.
-/

noncomputable section
namespace CharTwo.Vertex.Free

open Regular
set_option autoImplicit false

variable {σ K R B : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

theorem word_power (r : σ → R) (g : B → R) (b : B) (a : σ →₀ ℕ) (i : σ) (m : ℕ) :
    word r g (b,Finsupp.single i m+a) = r i ^ m * word r g (b,a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_comm m 1,Finsupp.single_add,add_assoc,word_succ,ih,pow_add,pow_one,mul_assoc]

theorem weight_power (d : ℕ) (w : B → ℕ) (b : B) (a : σ →₀ ℕ) (i : σ) (m : ℕ) :
    weight d w (b,Finsupp.single i m+a) = m*d + weight d w (b,a) := by
  rw [weight,weight,map_add,Finsupp.degree_single,mul_add,mul_comm d m,add_assoc]

namespace Presentation

variable [Fintype σ] (P : Presentation K H d w r g)

def strip (i : σ) (m : ℕ) : R →ₗ[K] R :=
  P.basis.constr K fun k => if m ≤ k.2 i then word r g (k.1,k.2-Finsupp.single i m) else 0

theorem strip_word (i : σ) (m : ℕ) (b : B) (a : σ →₀ ℕ) :
    P.strip i m (word r g (b,a)) =
      if m ≤ a i then word r g (b,a-Finsupp.single i m) else 0 := by
  rw [← P.basis_eq,strip,Module.Basis.constr_basis]

theorem strip_power (i : σ) (m : ℕ) (x : R) : P.strip i m (x*r i^m) = x := by
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hx
    rw [mul_comm,← word_power,P.strip_word,Finsupp.add_apply,Finsupp.single_eq_same,
      ite_eq_left (by omega),add_tsub_cancel_left]
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ hx hy => rw [add_mul,map_add,hx,hy]
  | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx]

theorem strip_other {i j : σ} (h : i ≠ j) (m n : ℕ) (x : R) :
    P.strip i m (x*r j^n) = P.strip i m x * r j^n := by
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hx
    rw [mul_comm,← word_power,P.strip_word,P.strip_word,Finsupp.add_apply,
      Finsupp.single_eq_of_ne h,zero_add]
    split
    · next ha =>
        have he : Finsupp.single j n + a - Finsupp.single i m =
            Finsupp.single j n + (a - Finsupp.single i m) := by
          ext k
          rw [Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.tsub_apply]
          have hle : Finsupp.single i m k ≤ a k := Finsupp.single_le_iff.mpr ha k
          omega
        rw [he,word_power,mul_comm]
    rw [zero_mul]
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add _ _ _ _ hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx,map_smul,smul_mul_assoc]

theorem strip_projection (G : Grading (algebraMap K R) H) (i : σ) (m : ℕ) (q : ℤ) (x : R) :
    P.strip i m (G.proj q x) = G.proj (q-(m : ℤ)*d) (P.strip i m x) := by
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hx
    rw [G.on_pure (P.term G _),apply_ite (P.strip i m),map_zero,P.strip_word]
    by_cases ha : m ≤ a i
    · rw [ite_eq_left ha]
      have he : weight d w (b,a) = m*d + weight d w (b,a-Finsupp.single i m) := by
          rw [← weight_power,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr ha)]
      rw [G.on_pure (P.term G _),he,Nat.cast_add,Nat.cast_mul]
      split
      · rw [ite_eq_left (by omega)]
      rw [ite_eq_right (by omega)]
    rw [ite_eq_right ha,map_zero,ite_self]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul c x _ hx => rw [G.smul,map_smul,hx,map_smul,G.smul]

theorem strip_degree (G : Grading (algebraMap K R) H) (i : σ) (m : ℕ)
    {q : ℤ} {x : R} (hx : H q x) : H (q-(m : ℤ)*d) (P.strip i m x) :=
  (G.fixed_iff _ _).mp ((P.strip_projection G i m q x).symm.trans (congrArg _ (G.fixed hx)))

end Presentation
end CharTwo.Vertex.Free
