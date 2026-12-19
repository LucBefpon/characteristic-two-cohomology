import CharTwo.SymbolJet

/-!
# Leading coefficients of finite jets

For functions of order at least `n`, the degree-`n` coefficient depends
only on the velocity. The proof uses ideal multiplication induction.
Smoothness is used only to guarantee that such a jet exists at any
specified length, which makes the coefficient unique.
-/

namespace CharTwo.Symbol.Direction
open Polynomial Jets
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} (D : Direction G B)

/-- A coefficient determined by the velocity on every sufficiently long jet. -/
def Leading (n : ℕ) (a : A) (b : B) : Prop :=
  ∀ ⦃k : ℕ⦄, n + 2 ≤ k → ∀ J : A →ₐ[K] Trunc B k, D.IsJet J →
    ∀ p, J a = cut K k p → X ^ n ∣ p ∧ p.coeff n = b

private theorem leading_congr {k n : ℕ} {p q : B[X]} (he : cut K k p = cut K k q)
    (hk : n+2 ≤ k) {b : B} (hq : X^n ∣ q ∧ q.coeff n = b) :
    X ^ n ∣ p ∧ p.coeff n = b := by
  refine ⟨X_pow_dvd_iff.mpr ?_, (coeff_eq he (by omega : n < k)).trans hq.2⟩
  intro i hi
  exact (coeff_eq he (by omega : i < k)).trans (X_pow_dvd_iff.mp hq.1 i hi)

theorem leading_zero (a : A) : D.Leading 0 a (algebraMap K B (G.ε a)) := by
  intro k _ J hJ p hp
  exact ⟨by rw [pow_zero]; exact one_dvd _,
    (coeff_eq (hJ a p hp) (by decide : 0 < 2)).trans (D.first_zero a)⟩

theorem leading_one {a : A} (ha : a ∈ G.m) : D.Leading 1 a (D.v a) := by
  intro k _ J hJ p hp
  refine ⟨?_, (coeff_eq (hJ a p hp) (by decide : 1 < 2)).trans (D.first_one a)⟩
  rw [pow_one, X_dvd_iff, coeff_eq (hJ a p hp) (by decide : 0 < 2),
    D.first_zero, (G.mem_m a).mp ha, map_zero]

variable {D} {n i j : ℕ} {a a' : A} {b b' : B}

theorem Leading.add (ha : D.Leading n a b) (ha' : D.Leading n a' b') :
    D.Leading n (a+a') (b+b') := by
  intro k hk J hJ p hp
  obtain ⟨u, hu⟩ := cut_surjective (K := K) k (J a)
  obtain ⟨v, hv⟩ := cut_surjective (K := K) k (J a')
  have h₁ := ha hk J hJ u hu.symm
  have h₂ := ha' hk J hJ v hv.symm
  apply leading_congr (K := K) (q := u+v) _ hk
  · exact ⟨dvd_add h₁.1 h₂.1, by rw [coeff_add, h₁.2, h₂.2]⟩
  · rw [← hp, map_add, map_add, hu, hv]

theorem Leading.mul (ha : D.Leading i a b) (ha' : D.Leading j a' b') :
    D.Leading (i+j) (a*a') (b*b') := by
  intro k hk J hJ p hp
  obtain ⟨u, hu⟩ := cut_surjective (K := K) k (J a)
  obtain ⟨v, hv⟩ := cut_surjective (K := K) k (J a')
  have h₁ := ha (by omega : i+2 ≤ k) J hJ u hu.symm
  have h₂ := ha' (by omega : j+2 ≤ k) J hJ v hv.symm
  apply leading_congr (K := K) (q := u*v) _ hk
  · exact ⟨by rw [pow_add]; exact mul_dvd_mul h₁.1 h₂.1,
      by rw [coeff_divisible_mul h₁.1 h₂.1, h₁.2, h₂.2]⟩
  · rw [← hp, map_mul, map_mul, hu, hv]

variable (D) in
theorem leading_exists (ha : a ∈ G.m ^ n) : ∃ b, D.Leading n a b := by
  induction n generalizing a with
  | zero => exact ⟨_, D.leading_zero a⟩
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      obtain ⟨u, hu⟩ := ih hx
      exact ⟨_, hu.mul (D.leading_one hy)⟩
    · rintro _ _ ⟨b, hb⟩ ⟨c, hc⟩
      exact ⟨_, hb.add hc⟩

theorem Leading.unique (smooth : G.Smooth) (h : D.Leading n a b) (h' : D.Leading n a b') :
    b = b' := by
  obtain ⟨J, hJ⟩ := D.jets smooth (n+2) (by omega)
  obtain ⟨p, hp⟩ := cut_surjective (K := K) _ (J a)
  exact (h le_rfl J hJ p hp.symm).2.symm.trans (h' le_rfl J hJ p hp.symm).2

theorem Leading.zero (smooth : G.Smooth) (h : D.Leading n a b) (ha : a ∈ G.m ^ (n+1)) :
    b = 0 := by
  obtain ⟨b', h'⟩ := D.leading_exists ha
  obtain ⟨J, hJ⟩ := D.jets smooth (n+1+2) (by omega)
  obtain ⟨p, hp⟩ := cut_surjective (K := K) _ (J a)
  rw [← (h (by omega) J hJ p hp.symm).2]
  exact X_pow_dvd_iff.mp (h' le_rfl J hJ p hp.symm).1 n (Nat.lt_succ_self _)

variable (D) (smooth : G.Smooth)

/-- The unique leading symbol in the test algebra. -/
def value (n : ℕ) (a : A) (ha : a ∈ G.m ^ n) : B := Classical.choose (D.leading_exists ha)

theorem value_leading (n : ℕ) (a : A) (ha : a ∈ G.m ^ n) : D.Leading n a (D.value n a ha) :=
  Classical.choose_spec (D.leading_exists ha)

def pieces (smooth : G.Smooth) : OnPieces (adic G.m) B where
  val := D.value
  add n a b ha hb := (D.value_leading _ _ _).unique smooth
    ((D.value_leading n a ha).add (D.value_leading n b hb))
  kill n a ha ht := (D.value_leading n a ha).zero smooth ht

theorem pieces_lift_term (ha : a ∈ G.m ^ n) :
    (D.pieces smooth).lift (term (adic G.m) n a ha) = D.value n a ha :=
  OnPieces.lift_term _ _ _ _

def evaluateRing (smooth : G.Smooth) : Gr (adic G.m) →+* B :=
  ringOfTerms (D.pieces smooth).lift
    (by
      rw [← term_one (adic G.m) (mem_zero _ _), D.pieces_lift_term]
      exact ((D.value_leading _ _ _).unique smooth (D.leading_zero 1)).trans (by simp))
    (by
      intro i j a c ha hc
      rw [term_mul, D.pieces_lift_term, D.pieces_lift_term, D.pieces_lift_term]
      exact (D.value_leading _ _ _).unique smooth
        ((D.value_leading _ _ ha).mul (D.value_leading _ _ hc)))

theorem evaluateRing_term (ha : a ∈ G.m ^ n) :
    D.evaluateRing smooth (term (adic G.m) n a ha) = D.value n a ha :=
  D.pieces_lift_term smooth ha

/-- Evaluation on the associated graded obtained from the square-zero
lifting property of the coordinate algebra. -/
def evaluate (smooth : G.Smooth) : Gr (adic G.m) →ₐ[K] B where
  __ := D.evaluateRing smooth
  commutes' k := by
    change D.evaluateRing smooth (algebraMap K (Gr (adic G.m)) k) = _
    rw [gr_algebraMap, D.evaluateRing_term]
    exact ((D.value_leading _ _ _).unique smooth (D.leading_zero _)).trans (by simp)

theorem evaluate_linear (ha : a ∈ G.m ^ 1) :
    D.evaluate smooth (term (adic G.m) 1 a ha) = D.v a :=
  (D.evaluateRing_term smooth ha).trans
    ((D.value_leading _ _ _).unique smooth (D.leading_one (by simpa only [pow_one] using ha)))

end
end CharTwo.Symbol.Direction
