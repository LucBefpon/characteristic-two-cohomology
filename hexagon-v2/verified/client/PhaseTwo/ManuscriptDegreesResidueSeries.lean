import PhaseTwo.ManuscriptDegreesResidueDimension

/-! # Cutting the character series by a regular sequence of Frobenius powers -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

open Regular
variable [Fintype M]

abbrev Group (M : Type) [AddCommGroup M] := AddMonoidAlgebra ℤ M
def row (I : Ideal B) (q : ℕ) : Group M :=
  .ofCoeff (Finsupp.ofSupportFinite (dimension red d u I q) (Set.toFinite _))
def series (I : Ideal B) : Formal.Series (Group M) :=
  Formal.sum (row red d u I) id Formal.locallyFinite_id

theorem coefficient (I : Ideal B) (q : ℕ) (a : M) :
    (MvPowerSeries.coeff (Finsupp.single () q) (series red d u I)).coeff a = dimension red d u I q a := by
  rw [series,Formal.coefficient_id]
  rfl

theorem mul_X_pow (I : Ideal B) (e q : ℕ) (a : M) :
    (MvPowerSeries.coeff (Finsupp.single () q) ((MvPowerSeries.X ())^e * series red d u I)).coeff a =
      dimension red d u I ((q : ℤ)-e) a := by
  rw [MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_single,←Finsupp.single_tsub,one_mul]
  split
  · next h => rw [coefficient,Nat.cast_sub h]
  rw [neg_dim red d u I (by omega)]
  rfl

theorem cut {I : Ideal B} (hI : Stable red d u I) {e : ℕ} {x : B} (hx : x ∈ part red d u e 0)
    (hc : ∀ y, x*y ∈ I → y ∈ I) :
    series red d u (over I x) = (1 - (MvPowerSeries.X ())^e) * series red d u I := by
  rw [sub_mul,one_mul]
  apply Formal.ext
  intro q
  rw [map_sub]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  exact (coefficient red d u (over I x) q a).trans ((regular red d u hI hx hc q a).trans
    (congrArg₂ (· - ·) (coefficient red d u I q a).symm (mul_X_pow red d u I e q a).symm))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → Untwist K G.H}
    {e : ℕ} {T : Finset σ}

theorem chain (h : Chain r T) (hr : ∀ i, r i ∈ part red d u e 0)
    (hi : Stable red d u (generated r T)) :
    Stable red d u (generated r Finset.univ) ∧
    series red d u (generated r Finset.univ) =
      (1 - (MvPowerSeries.X ())^e)^(Fintype.card σ - T.card) * series red d u (generated r T) := by
  induction h with
  | done => exact ⟨hi,by rw [Finset.card_univ,tsub_self,pow_zero,one_mul]⟩
  | @step S i fresh hc _ ih =>
    have hg : generated r (insert i S) = over (generated r S) (r i) := by
      rw [generated,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm]
    have hn := (hi.over_ideal red d u (hr i))
    rw [←hg] at hn
    obtain ⟨h₁,h₂⟩ := ih hn
    have ht := Finset.card_le_univ (insert i S)
    rw [Finset.card_insert_of_notMem fresh] at ht h₂
    rw [hg,cut red d u hi (hr i) hc,← mul_assoc,← pow_succ,
      show Fintype.card σ - (S.card+1)+1 = Fintype.card σ-S.card from by omega] at h₂
    exact ⟨h₁,h₂⟩

theorem numerator (h : Chain r ∅) (hr : ∀ i, r i ∈ part red d u e 0) :
    Stable red d u (generated r Finset.univ) ∧
    series red d u (generated r Finset.univ) =
      (1 - (MvPowerSeries.X ())^e) ^ Fintype.card σ * series red d u ⊥ := by
  have hz : generated r ∅ = ⊥ := by simp [generated]
  have hi : Stable red d u (generated r ∅) := by
    rw [hz]
    intro x hx q a
    rw [Ideal.mem_bot] at hx ⊢
    rw [hx,map_zero]
  simpa only [Finset.card_empty,tsub_zero,hz] using chain red d u h hr hi


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
