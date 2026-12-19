import CharTwo.SymbolTopRows

/-!
# Lifting a top diagonal character through the tensor blocks

The hypotheses on the quotient are linear factorization and
equivariance, together with explicit representatives of the distinguished
pure tensors. The Tate quotient's highest-vector and uniqueness
statements follow from the block computation.
-/
namespace CharTwo.Symbol
open Frontier.Tate Flip
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K V R Γ Λ E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R] [Group Γ] [AddCommGroup E] [Module K E]
  {W : Weights K Γ Λ} {r : Doubled W} {n : ℕ}

/-- Ordinary (untwisted) representations for the self-dual factors. -/
structure Lines (r : Doubled W) (n : ℕ) (M : r.Index n → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] where
  act : ∀ i, Action K Γ (M i)
  v : ∀ i, M i
  weight : ∀ i, v i ∈ W.eig (act i) (r.half n i)
  line : ∀ i y, (∀ u ∈ W.upper, act i u y = y) → ∃ c : K, y = c • v i

variable {M : r.Index n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  (L : Lines r n M)

theorem Lines.isolate [CharP K 2] [∀ i, Module.Finite K (M i)]
    (perfect : ∀ x : K, ∃ y, y^2 = x) {j : Λ}
    (z : ∀ i, H (flip K (M i))) (hn : ∃ i, z i ≠ 0)
    (hu : ∀ i, ∀ u ∈ W.upper, move (L.act i u) (z i) = z i)
    (ht : ∀ i, ∀ t ∈ W.torus, move (L.act i t) (z i) = W.χ j t • z i) :
    ∃ i, j = r.wt n i ∧ (∀ k, k ≠ i → z k = 0) ∧
      ∃ c : K, c ≠ 0 ∧ z i = c • tensorClass K (L.v i) := by
  have hc : ∀ i, z i ≠ 0 → j = r.wt n i ∧
      ∃ c : K, c ≠ 0 ∧ z i = c • tensorClass K (L.v i) := by
    intro i hi
    obtain ⟨h,hc⟩ := Flip.highest perfect (L.weight i) (L.line i) hi (hu i) (ht i)
    refine ⟨?_,hc⟩
    by_contra hne
    obtain ⟨t,ht,hne'⟩ := W.separate hne
    exact hne' ((h t ht).trans (r.double n i t ht).symm)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨he,hh⟩ := hc i hi
  refine ⟨i,he,fun k hki => ?_,hh⟩
  by_contra h
  exact hki (r.distinct n ((hc k h).1.symm.trans he))

namespace Stage
variable {s : V →ₗ[K] V} {P Q : Stage s} {ρ : Action K Γ V} {e : V →ₗ[K] R}

/-- A decomposition with specified top matrix coefficients.
The condition on the test is only for these specific representatives. -/
structure Factors (P Q : Stage s) (ρ : Action K Γ V) (e : V →ₗ[K] R)
    (L : Lines r n M) (E : Type) [AddCommGroup E] [Module K E] where
  q : Projection P Q (swap K M E)
  diagonal : ∀ g, ∀ x y : Q.space, ρ g x.val = y.val → ∀ i,
    TensorProduct.map (L.act i g) (L.act i g) ((q.p x).1 i) = (q.p y).1 i
  normalized : ∀ i, ∃ y : fixed Q.act,
    y.val.val ∈ W.eig ρ (r.wt n i) ∧ e y.val.val ≠ 0 ∧
    (q.p y.val).1 i = L.v i ⊗ₜ[K] L.v i ∧
    ∀ k, k ≠ i → (q.p y.val).1 k = 0

namespace Factors
variable {L} (F : Factors P Q ρ e L E)

include F in
theorem top [CharP K 2] [∀ i, Module.Finite K (M i)]
    (perfect : ∀ x : K, ∃ y, y^2 = x)
    (hQ : Weights.Stable ρ Q.space) (comm : ∀ g x, s (ρ g x) = ρ g (s x)) :
    P.TopLifts Q e W ρ (2*n) := by
  intro j a ha hfix hw hu hn
  let x : fixed Q.act := ⟨⟨a,ha⟩,Subtype.ext hfix⟩
  let gx (g : Γ) : fixed Q.act :=
    ⟨⟨ρ g a,hQ g a ha⟩,Subtype.ext ((comm g a).trans (congrArg (ρ g) hfix))⟩
  have hmove (i : r.Index n) (g : Γ) :
      move (L.act i g) (F.q.components x i) = F.q.components (gx g) i :=
    F.q.components_move x (gx g) i (L.act i g) (F.diagonal g _ _ rfl i)
  have hupper : ∀ i, ∀ u ∈ W.upper, move (L.act i u) (F.q.components x i) = F.q.components x i := by
    intro i u h
    rw [hmove, F.q.components_norm (x := gx u) (y := x) (hu u h)]
  have htorus : ∀ i, ∀ t ∈ W.torus,
      move (L.act i t) (F.q.components x i) = W.χ j t • F.q.components x i := by
    intro i t h
    have he : gx t = W.χ j t • x := Subtype.ext (Subtype.ext ((W.mem_eig _).mp hw t h))
    rw [hmove, he, map_smul, Pi.smul_apply]
  obtain ⟨i,hji,hzero,c,hc,hi⟩ :=
    L.isolate perfect (F.q.components x) (F.q.components_some (x := x) hn) hupper htorus
  obtain ⟨y,hy,he,ht,hoff⟩ := F.normalized i
  have heq : F.q.components x = F.q.components (c • y) := by
    rw [map_smul]
    funext k
    rw [Pi.smul_apply]
    by_cases hki : k = i
    · subst k
      rw [hi, F.q.components_tensor y i (L.v i) ht]
    · rw [hzero k hki,F.q.components_off y k (hoff k hki),smul_zero]
  rw [hji]
  exact ⟨r.height _ _,_, (W.eig ρ _).smul_mem c hy, by
    rw [map_smul]
    exact smul_ne_zero hc he, (F.q.components_eq x (c • y)).mp heq⟩

end Factors
end Stage
end
end CharTwo.Symbol
