import CharTwo.DegreeTableBase
import CharTwo.Restricted
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Explicit Characteristic-2 Chevalley Restricted Lie Algebra Differential (`cascade.tex`, `degrees.tex`)

Defines the polynomial differential `dQ` (`chevDer K R`) on the full characteristic-2
Chevalley restricted Lie algebra attached to any `CartanSystem n` `R` (with root-string
lengths ≤ 3, covering all types `A, B, C, D, E, F`):
- `h_i^{[2]} = h_i`, `E_r^{[2]} = 0`,
- `[h_i, E_r] = ⟨r, α_i^∨⟩ E_r`, `[E_r, E_{-r}] = ∑_i (r^∨)_i h_i`,
- `[E_x, E_y] = (a + 1) E_{x+y}` (`cascade.tex` `eq:string`: nonzero in char 2 iff `x + y ∈ Φ ∧ x - y ∉ Φ`).

Also provides:
- `chevDer_negVar`: clean split of `dQ(c_β)` into toral, negative-root (`B₁⁻`), and
  positive-root (`U`-action) pieces,
- `borelDer`: restriction to the negative Borel kernel `B₁⁻` (`e_α = 0`),
- `cascadeEval`: evaluation at the cascade element `X = ∑_{β ∈ K} E_{-β}`,
- `posRootAction`: action of the positive root subgroup `x_α(t)` on `Q_B = K[c_β]`,
- `sum_eq_zero_of_involution`: char-2 fixed-point-free involution cancellation lemma.
-/

namespace CharTwo.Spin
open CharTwo CharTwo.DegreeTable MvPolynomial
noncomputable section
set_option autoImplicit false

section CharTwoSum

/-- Fixed-point-free involution cancellation in any characteristic-2 vector space. -/
theorem sum_eq_zero_of_involution {K M α : Type} [Field K] [CharP K 2]
    [AddCommGroup M] [Module K M] {S : Finset α} (f : α → M) (ι : α → α)
    (hmem : ∀ a ∈ S, ι a ∈ S) (hinv : ∀ a ∈ S, ι (ι a) = a)
    (hne : ∀ a ∈ S, ι a ≠ a) (heq : ∀ a ∈ S, f (ι a) = f a) :
    ∑ a ∈ S, f a = 0 := by
  refine Finset.sum_involution (fun a _ => ι a) ?_ ?_ hmem hinv
  · intro a ha
    rw [heq a ha]
    have h2 : (2 : K) • f a = 0 := by
      have : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [this, zero_smul]
    rwa [two_smul] at h2
  · intro a ha _ heq'
    exact (hne a ha heq').elim

end CharTwoSum

section Chevalley

variable {n : ℕ} (R : CartanSystem n)

/-- Signed roots of `R`: `(true, β)` represents `+β`, `(false, β)` represents `-β`. -/
abbrev SignedRoot (R : CartanSystem n) : Type := Bool × ↥R.posRoots

/-- Vector in simple-root coordinates `Fin n → ℤ` associated to a signed root. -/
def signedVec (r : SignedRoot R) : Fin n → ℤ :=
  if r.1 then r.2.val else -r.2.val

theorem signedVec_pos (β : ↥R.posRoots) : signedVec R (true, β) = β.val := rfl
theorem signedVec_neg (β : ↥R.posRoots) : signedVec R (false, β) = -β.val := rfl

theorem signedVec_injective : Function.Injective (signedVec R) := by
  rintro ⟨b₁, β₁⟩ ⟨b₂, β₂⟩ h
  have hpos₁ : 0 < coordSum β₁.val :=
    coordSum_pos_of_nonneg (R.pos_nonneg _ β₁.property) (R.pos_nonzero _ β₁.property)
  have hpos₂ : 0 < coordSum β₂.val :=
    coordSum_pos_of_nonneg (R.pos_nonneg _ β₂.property) (R.pos_nonzero _ β₂.property)
  have hcs := congrArg coordSum h
  cases b₁ <;> cases b₂
  · simp only [signedVec_neg] at h
    exact Prod.ext rfl (Subtype.ext (neg_injective h))
  · simp only [signedVec_neg, signedVec_pos] at hcs
    have hneg : coordSum (-β₁.val) = -coordSum β₁.val := by
      simp only [coordSum, Pi.neg_apply, Finset.sum_neg_distrib]
    omega
  · simp only [signedVec_neg, signedVec_pos] at hcs
    have hneg : coordSum (-β₂.val) = -coordSum β₂.val := by
      simp only [coordSum, Pi.neg_apply, Finset.sum_neg_distrib]
    omega
  · simp only [signedVec_pos] at h
    exact Prod.ext rfl (Subtype.ext h)

/-- Predicate testing whether a vector `v : Fin n → ℤ` is a signed root `±β` (`β ∈ R.posRoots`). -/
def IsSignedRoot (v : Fin n → ℤ) : Prop :=
  v ∈ R.posRoots ∨ -v ∈ R.posRoots

theorem isSignedRoot_neg_iff (v : Fin n → ℤ) :
    IsSignedRoot R (-v) ↔ IsSignedRoot R v := by
  unfold IsSignedRoot
  rw [neg_neg, or_comm]

theorem isSignedRoot_sub_comm (u v : Fin n → ℤ) :
    IsSignedRoot R (u - v) ↔ IsSignedRoot R (v - u) := by
  rw [← isSignedRoot_neg_iff R (u - v), neg_sub]

/-- Basis index type of the simply connected Chevalley restricted Lie algebra `g`:
toral elements `h_i` (`Fin n`) and root vectors `E_r` (`SignedRoot R`). -/
abbrev ChevIdx (R : CartanSystem n) : Type := Fin n ⊕ SignedRoot R

/-- Basis index type of the negative Borel subalgebra `Lie B⁻`: `h_i` and `E_{-β}`. -/
abbrev BorelIdx (R : CartanSystem n) : Type := Fin n ⊕ ↥R.posRoots

variable (K : Type) [Field K]

/-- Coordinate `t_i = h_i^*` in `K[g]`. -/
def toralVar (i : Fin n) : MvPolynomial (ChevIdx R) K := X (Sum.inl i)

/-- Coordinate `E_r^*` in `K[g]`. -/
def rootVar (r : SignedRoot R) : MvPolynomial (ChevIdx R) K := X (Sum.inr r)

/-- Coordinate `e_β = E_{+β}^*` in `K[g]`. -/
def posVar (β : ↥R.posRoots) : MvPolynomial (ChevIdx R) K := X (Sum.inr (true, β))

/-- Coordinate `c_β = E_{-β}^*` in `K[g]`. -/
def negVar (β : ↥R.posRoots) : MvPolynomial (ChevIdx R) K := X (Sum.inr (false, β))

open Classical in
/-- Unordered pairs `{x, y}` of signed roots with `x + y = r` and `x - y ∉ Φ`
(giving nonzero Chevalley bracket `[E_x, E_y] = E_r` in characteristic 2). -/
noncomputable def signedSplits (r : SignedRoot R) : Finset (Finset (SignedRoot R)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (SignedRoot R))).filter fun p =>
    (∑ u ∈ p, signedVec R u) = signedVec R r ∧
    ∀ x ∈ p, ∀ y ∈ p, x ≠ y → ¬ IsSignedRoot R (signedVec R x - signedVec R y)

open Classical in
/-- Unordered pairs `{γ, δ}` of positive roots with `γ + δ = β` and `γ - δ ∉ Φ`
(giving nonzero negative-root bracket `[E_{-γ}, E_{-δ}] = E_{-β}` in characteristic 2). -/
noncomputable def negSplits (β : ↥R.posRoots) : Finset (Finset ↥R.posRoots) :=
  (Finset.powersetCard 2 (Finset.univ : Finset ↥R.posRoots)).filter fun p =>
    (∑ γ ∈ p, γ.val) = β.val ∧
    ∀ γ ∈ p, ∀ δ ∈ p, γ ≠ δ → ¬ IsSignedRoot R (γ.val - δ.val)

/-- Value of the Chevalley restricted differential `dQ` on each linear coordinate of `g`. -/
def chevDerGen : ChevIdx R → MvPolynomial (ChevIdx R) K
  | Sum.inl i =>
      toralVar R K i ^ 2 +
        ∑ β : ↥R.posRoots, ((R.coroot β.val i : ℤ) : K) • (posVar R K β * negVar R K β)
  | Sum.inr r =>
      (∑ i : Fin n, ((cartanPair R.C (signedVec R r) (unitVec i) : ℤ) : K) •
          (toralVar R K i * rootVar R K r)) +
        ∑ p ∈ signedSplits R r, ∏ u ∈ p, rootVar R K u

/-- The Chevalley polynomial differential `dQ` on `K[g] = MvPolynomial (ChevIdx R) K`. -/
def chevDer : Derivation K (MvPolynomial (ChevIdx R) K) (MvPolynomial (ChevIdx R) K) :=
  mkDerivation K (chevDerGen R K)

@[simp] theorem chevDer_X (i : ChevIdx R) :
    chevDer R K (X i) = chevDerGen R K i :=
  mkDerivation_X K (chevDerGen R K) i

theorem chevDer_prod {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f : ι → MvPolynomial (ChevIdx R) K) :
    chevDer R K (∏ a ∈ S, f a) = ∑ a ∈ S, (∏ b ∈ S.erase a, f b) * chevDer R K (f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (by simp [ha])]
    ring

open Classical in
/-- Expansion of `dQ(c_β)` into toral (`t_i c_β`), negative-root (`c_γ c_δ`), and
positive-root (`e_α c_{β+α}`) pieces in characteristic two. -/
theorem chevDer_negVar [CharP K 2] (β : ↥R.posRoots) :
    chevDer R K (negVar R K β) =
      (∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
          (toralVar R K i * negVar R K β)) +
      (∑ p ∈ negSplits R β, ∏ γ ∈ p, negVar R K γ) +
      (∑ α : ↥R.posRoots, ∑ γ : ↥R.posRoots,
        if γ.val = β.val + α.val ∧ ¬ IsSignedRoot R (β.val + (2 : ℤ) • α.val) then
          posVar R K α * negVar R K γ
        else 0) := by
  classical
  have h1 : chevDer R K (negVar R K β) = chevDerGen R K (Sum.inr (false, β)) :=
    chevDer_X R K (Sum.inr (false, β))
  rw [h1]
  unfold chevDerGen
  dsimp only
  -- 1. Toral term: -⟨β, α_i^∨⟩ = ⟨β, α_i^∨⟩ in char 2
  have htoral :
      (∑ i : Fin n, ((cartanPair R.C (signedVec R (false, β)) (unitVec i) : ℤ) : K) •
          (toralVar R K i * rootVar R K (false, β))) =
      ∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
          (toralVar R K i * negVar R K β) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signedVec_neg, cartanPair_neg_left, Int.cast_neg, CharTwo.neg_eq]
    rfl
  rw [htoral, add_assoc]
  congr 1
  -- 2. Partition `signedSplits R (false, β)` into (neg, neg) and (pos, neg)
  let S_all := signedSplits R (false, β)
  let embNeg : Finset ↥R.posRoots → Finset (SignedRoot R) :=
    fun p => p.image (fun γ => (false, γ))
  let embMix : ↥R.posRoots × ↥R.posRoots → Finset (SignedRoot R) :=
    fun q => {(true, q.1), (false, q.2)}
  let P_mix : Finset (↥R.posRoots × ↥R.posRoots) :=
    Finset.univ.filter fun q =>
      q.2.val = β.val + q.1.val ∧ ¬ IsSignedRoot R (β.val + (2 : ℤ) • q.1.val)
  have hS_eq : S_all = (negSplits R β).image embNeg ∪ P_mix.image embMix := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, S_all, signedSplits, negSplits, P_mix,
      Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_univ]
    constructor
    · rintro ⟨hcard, hsum, hnodiff⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [Finset.sum_pair hxy, signedVec_neg] at hsum
      have hnd : ¬ IsSignedRoot R (signedVec R x - signedVec R y) :=
        hnodiff x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxy
      rcases x with ⟨bx, αx⟩
      rcases y with ⟨by_, αy⟩
      cases bx <;> cases by_
      · -- Both negative
        left
        have hne : αx ≠ αy := fun h => hxy (Prod.ext rfl h)
        refine ⟨{αx, αy}, ⟨Finset.card_pair hne, ?_, ?_⟩, ?_⟩
        · rw [Finset.sum_pair hne]
          simp only [signedVec_neg] at hsum
          apply neg_injective
          rw [neg_add]
          exact hsum
        · intro γ hγ δ hδ hγδ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hγ hδ
          simp only [signedVec_neg] at hnd
          rcases hγ with rfl | rfl <;> rcases hδ with rfl | rfl
          · exact (hγδ rfl).elim
          · rwa [show -γ.val - -δ.val = -(γ.val - δ.val) by abel, isSignedRoot_neg_iff] at hnd
          · rwa [show -δ.val - -γ.val = γ.val - δ.val by abel] at hnd
          · exact (hγδ rfl).elim
        · ext z; simp [embNeg]
      · -- x negative, y positive
        right
        refine ⟨(αy, αx), ⟨?_, ?_⟩, ?_⟩
        · simp only [signedVec_neg, signedVec_pos] at hsum
          have := congrArg Neg.neg hsum; rw [neg_neg] at this; rw [← this]; abel
        · simp only [signedVec_neg, signedVec_pos] at hnd hsum
          have h1 : αx.val = β.val + αy.val := by
            have := congrArg Neg.neg hsum; rw [neg_neg] at this; rw [← this]; abel
          have h2 : -αx.val - αy.val = -(β.val + (2 : ℤ) • αy.val) := by
            rw [h1, two_smul]; abel
          rwa [h2, isSignedRoot_neg_iff] at hnd
        · ext z; simp [embMix, or_comm]
      · -- x positive, y negative
        right
        refine ⟨(αx, αy), ⟨?_, ?_⟩, ?_⟩
        · simp only [signedVec_neg, signedVec_pos] at hsum
          have := congrArg Neg.neg hsum; rw [neg_neg] at this; rw [← this]; abel
        · simp only [signedVec_neg, signedVec_pos] at hnd hsum
          have h1 : αy.val = β.val + αx.val := by
            have := congrArg Neg.neg hsum; rw [neg_neg] at this; rw [← this]; abel
          have h2 : αx.val - -αy.val = β.val + (2 : ℤ) • αx.val := by
            rw [h1, two_smul]; abel
          rwa [h2] at hnd
        · ext z; simp [embMix]
      · -- Both positive: impossible by coordSum
        exfalso
        simp only [signedVec_pos] at hsum
        have hcs := congrArg coordSum hsum
        rw [coordSum_add] at hcs
        have hp1 := coordSum_pos_of_nonneg (R.pos_nonneg _ αx.property) (R.pos_nonzero _ αx.property)
        have hp2 := coordSum_pos_of_nonneg (R.pos_nonneg _ αy.property) (R.pos_nonzero _ αy.property)
        have hp3 := coordSum_pos_of_nonneg (R.pos_nonneg _ β.property) (R.pos_nonzero _ β.property)
        have hneg : coordSum (-β.val) = -coordSum β.val := by
          simp only [coordSum, Pi.neg_apply, Finset.sum_neg_distrib]
        omega
    · rintro (⟨q, ⟨hcard, hsum, hnodiff⟩, rfl⟩ | ⟨⟨α, γ⟩, ⟨hsum, hnodiff⟩, rfl⟩)
      · have hinj : Function.Injective (fun γ : ↥R.posRoots => ((false, γ) : SignedRoot R)) :=
          fun _ _ h => (Prod.mk.inj h).2
        refine ⟨by rw [Finset.card_image_of_injective _ hinj, hcard], ?_, ?_⟩
        · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          simp only [signedVec_neg, Finset.sum_neg_distrib, hsum]
        · intro x hx y hy hxy
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hy
          have hγδ : γ ≠ δ := fun h => hxy (congrArg _ h)
          simp only [signedVec_neg]
          rw [show -γ.val - -δ.val = -(γ.val - δ.val) by abel, isSignedRoot_neg_iff]
          exact hnodiff γ hγ δ hδ hγδ
      · have hne : ((true, α) : SignedRoot R) ≠ (false, γ) := by simp
        refine ⟨Finset.card_pair hne, ?_, ?_⟩
        · rw [Finset.sum_pair hne, signedVec_pos, signedVec_neg, signedVec_neg, hsum]; abel
        · intro x hx y hy hxy
          simp only [embMix, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · simp only [signedVec_pos, signedVec_neg]
            rwa [show α.val - -γ.val = β.val + (2 : ℤ) • α.val by rw [hsum, two_smul]; abel]
          · simp only [signedVec_pos, signedVec_neg]
            rw [show -γ.val - α.val = -(β.val + (2 : ℤ) • α.val) by rw [hsum, two_smul]; abel,
              isSignedRoot_neg_iff]
            exact hnodiff
          · exact (hxy rfl).elim
  have hdisj : Disjoint ((negSplits R β).image embNeg) (P_mix.image embMix) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨α, γ⟩, _, hEq⟩ := Finset.mem_image.mp hp2
    have hmem : ((true, α) : SignedRoot R) ∈ embNeg q := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    obtain ⟨δ, _, hδ⟩ := Finset.mem_image.mp hmem
    cases hδ
  have hinjNeg : Set.InjOn embNeg (negSplits R β : Set _) := by
    intro q₁ _ q₂ _ h
    ext γ
    have := Finset.ext_iff.mp h (false, γ)
    simpa [embNeg] using this
  have hinjMix : Set.InjOn embMix (P_mix : Set _) := by
    intro ⟨α₁, γ₁⟩ _ ⟨α₂, γ₂⟩ _ h
    have h1 : ((true, α₁) : SignedRoot R) ∈ embMix (α₂, γ₂) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    have h2 : ((false, γ₁) : SignedRoot R) ∈ embMix (α₂, γ₂) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [embMix, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Bool.true_eq_false, Bool.false_eq_true, false_and, or_false, false_or, true_and] at h1 h2
    exact Prod.ext h1 h2
  rw [show signedSplits R (false, β) = S_all from rfl, hS_eq, Finset.sum_union hdisj,
    Finset.sum_image hinjNeg, Finset.sum_image hinjMix]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2
  · rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨α, γ⟩ _ => ?_
    have hne : ((true, α) : SignedRoot R) ≠ (false, γ) := by simp
    exact Finset.prod_pair hne

/-! ### Negative Borel (`B₁⁻`) differential, cascade evaluation, and `U`-action -/

/-- Restriction map `K[g] → K[Lie B⁻]` setting all positive root coordinates `e_α ↦ 0`. -/
def borelRestrict : MvPolynomial (ChevIdx R) K →ₐ[K] MvPolynomial (BorelIdx R) K :=
  aeval fun idx => match idx with
    | Sum.inl i => X (Sum.inl i)
    | Sum.inr (true, _) => 0
    | Sum.inr (false, β) => X (Sum.inr β)

/-- Embedding `K[Lie B⁻] → K[g]` (sending `t_i ↦ t_i`, `c_β ↦ c_β`). -/
def ofBorel : MvPolynomial (BorelIdx R) K →ₐ[K] MvPolynomial (ChevIdx R) K :=
  aeval fun idx => match idx with
    | Sum.inl i => toralVar R K i
    | Sum.inr β => negVar R K β

/-- Differential `d_{B₁⁻}` on `K[Lie B⁻]`. -/
def borelDer : Derivation K (MvPolynomial (BorelIdx R) K) (MvPolynomial (BorelIdx R) K) :=
  mkDerivation K fun idx => match idx with
    | Sum.inl i => X (Sum.inl i) ^ 2
    | Sum.inr β =>
        (∑ i : Fin n, ((cartanPair R.C β.val (unitVec i) : ℤ) : K) •
            (X (Sum.inl i) * X (Sum.inr β))) +
          ∑ p ∈ negSplits R β, ∏ γ ∈ p, X (Sum.inr γ)

/-- `borelRestrict` intertwines `chevDer` on `ofBorel P` with `borelDer P`. -/
theorem borelRestrict_chevDer_ofBorel [CharP K 2] (P : MvPolynomial (BorelIdx R) K) :
    borelRestrict R K (chevDer R K (ofBorel R K P)) = borelDer R K P := by
  classical
  have hbo : ∀ Q : MvPolynomial (BorelIdx R) K, borelRestrict R K (ofBorel R K Q) = Q := by
    intro Q
    have hcomp : (borelRestrict R K).comp (ofBorel R K) = AlgHom.id K _ := by
      apply algHom_ext
      rintro (i | β) <;> simp [borelRestrict, ofBorel, toralVar, negVar]
    exact DFunLike.congr_fun hcomp Q
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p idx hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hbo p, hbo (X idx), hp]
    congr 2
    cases idx with
    | inl i =>
      simp only [ofBorel, aeval_X, toralVar, chevDer_X, chevDerGen, borelDer, mkDerivation_X,
        map_add, map_pow, map_sum, map_smul, map_mul, borelRestrict, posVar, zero_mul, smul_zero,
        Finset.sum_const_zero, add_zero]
    | inr β =>
      simp only [ofBorel, aeval_X]
      rw [chevDer_negVar]
      have hpos0 : (∑ α : ↥R.posRoots, ∑ γ : ↥R.posRoots,
          borelRestrict R K
            (if γ.val = β.val + α.val ∧ ¬ IsSignedRoot R (β.val + (2 : ℤ) • α.val) then
              posVar R K α * negVar R K γ
            else 0)) = 0 := by
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun γ _ => ?_
        split_ifs
        · simp [borelRestrict, posVar, negVar]
        · exact map_zero _
      simp only [borelDer, mkDerivation_X, map_add, map_sum, map_smul, map_mul, map_prod]
      rw [hpos0, add_zero]
      simp [borelRestrict, toralVar, negVar]

/-- Any cocycle in `K[Lie B⁻]` for the full Chevalley differential `chevDer` is automatically
a cocycle for the negative Borel kernel differential `borelDer` (`B₁⁻`). -/
theorem borelDer_eq_zero_of_chevDer [CharP K 2] {P : MvPolynomial (BorelIdx R) K}
    (h : chevDer R K (ofBorel R K P) = 0) :
    borelDer R K P = 0 := by
  rw [← borelRestrict_chevDer_ofBorel, h, map_zero]

open Classical in
/-- Evaluation at the Kostant cascade element `X = ∑_{β ∈ K} E_{-β}`. -/
def cascadeEval : MvPolynomial (ChevIdx R) K →ₐ[K] K :=
  aeval fun idx => match idx with
    | Sum.inl _ => 0
    | Sum.inr (true, _) => 0
    | Sum.inr (false, β) => if β.val ∈ R.cascade then 1 else 0

open Classical in
/-- Length `h` from `β` to the positive end of the `α`-string (`β + j α ∈ Φ⁺` for `0 ≤ j ≤ h`). -/
def stringUp (α β : ↥R.posRoots) : ℕ :=
  (Finset.range 4).sup fun j => if β.val + (j : ℤ) • α.val ∈ R.posRoots then j else 0

open Classical in
/-- Positive root subgroup `x_α(t)` acting on `Q_B = K[c_β]` (`extremal.py` L42–52):
`c_β ↦ ∑_{j=0}^h C(h, j) t^j c_{β + j α}`. -/
def posRootAction (α : ↥R.posRoots) (t : K) :
    MvPolynomial ↥R.posRoots K →ₐ[K] MvPolynomial ↥R.posRoots K :=
  aeval fun β =>
    ∑ j ∈ Finset.range (stringUp R α β + 1),
      if h : β.val + (j : ℤ) • α.val ∈ R.posRoots then
        (Nat.choose (stringUp R α β) j : K) • (C (t ^ j) * X ⟨β.val + (j : ℤ) • α.val, h⟩)
      else 0

theorem stringUp_eq_zero {α β : ↥R.posRoots}
    (h1 : β.val + α.val ∉ R.posRoots) (h2 : β.val + (2 : ℤ) • α.val ∉ R.posRoots)
    (h3 : β.val + (3 : ℤ) • α.val ∉ R.posRoots) :
    stringUp R α β = 0 := by
  classical
  unfold stringUp
  apply le_antisymm _ (Nat.zero_le _)
  refine Finset.sup_le fun j hj => ?_
  rw [Finset.mem_range] at hj
  interval_cases j
  · simp
  · simp [h1]
  · simp only [Nat.cast_ofNat, h2, ↓reduceIte, le_refl]
  · simp only [Nat.cast_ofNat, h3, ↓reduceIte, le_refl]

theorem stringUp_eq_one {α β : ↥R.posRoots}
    (h1 : β.val + α.val ∈ R.posRoots)
    (h2 : β.val + (2 : ℤ) • α.val ∉ R.posRoots)
    (h3 : β.val + (3 : ℤ) • α.val ∉ R.posRoots) :
    stringUp R α β = 1 := by
  classical
  unfold stringUp
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    interval_cases j
    · simp
    · simp [h1]
    · simp only [Nat.cast_ofNat, h2, ↓reduceIte, Nat.zero_le]
    · simp only [Nat.cast_ofNat, h3, ↓reduceIte, Nat.zero_le]
  · have hmem : (1 : ℕ) ∈ Finset.range 4 := by decide
    have hle := Finset.le_sup (f := fun j : ℕ => if β.val + (j : ℤ) • α.val ∈ R.posRoots then j else 0) hmem
    simpa [h1] using hle

theorem posRootAction_X_zero {α β : ↥R.posRoots} (t : K) (h0 : stringUp R α β = 0) :
    posRootAction R K α t (X β) = X β := by
  classical
  unfold posRootAction
  rw [aeval_X, h0, Finset.sum_range_one]
  simp [β.property]

theorem posRootAction_X_one {α β : ↥R.posRoots} (t : K) (h1 : stringUp R α β = 1)
    (hmem : β.val + α.val ∈ R.posRoots) :
    posRootAction R K α t (X β) = X β + C t * X ⟨β.val + α.val, hmem⟩ := by
  classical
  unfold posRootAction
  rw [aeval_X, h1, Finset.sum_range_succ, Finset.sum_range_one]
  simp [β.property, hmem]

/-- Partition polynomial `∑_{S ∈ P} ∏_{β ∈ S} c_β` in `K[g]`. -/
def partPoly (P : Finset (Finset ↥R.posRoots)) : MvPolynomial (ChevIdx R) K :=
  ∑ S ∈ P, ∏ β ∈ S, negVar R K β

/-- Partition polynomial `∑_{S ∈ P} ∏_{β ∈ S} c_β` in `Q_B = K[c_β]`. -/
def partPolyQB (P : Finset (Finset ↥R.posRoots)) : MvPolynomial ↥R.posRoots K :=
  ∑ S ∈ P, ∏ β ∈ S, X β

/-- Partition polynomial `∑_{S ∈ P} ∏_{β ∈ S} c_β` in `K[Lie B⁻]`. -/
def partPolyBorel (P : Finset (Finset ↥R.posRoots)) : MvPolynomial (BorelIdx R) K :=
  ∑ S ∈ P, ∏ β ∈ S, X (Sum.inr β)

theorem ofBorel_partPolyBorel (P : Finset (Finset ↥R.posRoots)) :
    ofBorel R K (partPolyBorel R K P) = partPoly R K P := by
  simp [ofBorel, partPolyBorel, partPoly, map_sum, map_prod]

end Chevalley
end
end CharTwo.Spin
