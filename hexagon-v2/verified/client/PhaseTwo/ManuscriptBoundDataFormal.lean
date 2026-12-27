import PhaseTwo.ManuscriptBoundDataLift
import CharTwo.SymbolTorusPolynomial

/-! # Corollary 10.3, weight paths inside the positive Borel -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BorelLift

variable [IsAlgClosed K] [Algebra.FiniteType K A] {B : Subgroup (G.Point K)}
  {n : ℕ} {q : ℕ → A →ₗ[K] K} {a : Lattice r} (l : ℕ) [Fact l.Prime] [CharP K l]
include l

/- Project each successive lift onto its torus weight as in
SymbolTorusJets and pass to compatible coefficients as in SymbolTorusFormal. -/
theorem lift_weight (hb : T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    (hn : 0 < n) (hq : SubgroupJet B n q) (hw : T.JetWeight a n q) :
    ∃ p : ℕ → A →ₗ[K] K, SubgroupJet B (n+1) p ∧ T.JetWeight a (n+1) p ∧
      ∀ i, i < n → p i = q i := by
  obtain ⟨p,hp,hl⟩ := subgroup_lift l hq hc hn
  have hw' : T.JetWeight a n p := by
    intro i hi t x
    rw [hl i hi,hw i hi]
  exact ⟨_,T.projectJet_jet hb hp hw' hn,T.projectJet_weight _ _ _,T.projectJet_eq hw hl⟩

theorem formalPath (hb : T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    {v : G.lie} (hv : v ∈ subgroupLie B) (hw : T.Weight a v) :
    ∃ f : T.FormalPath B a, f.q 1 = v.val.lin := by
  let X (k : ℕ) := {p : ℕ → A →ₗ[K] K //
    SubgroupJet B (k+2) p ∧ T.JetWeight a (k+2) p}
  have hs (k : ℕ) (p : X k) : ∃ u : X (k+1), ∀ i, i < k+2 → u.val i = p.val i := by
    obtain ⟨f,hf,hw',he⟩ := lift_weight l hb hc (by omega : 0 < k+2) p.property.1 p.property.2
    exact ⟨⟨f,hf,hw'⟩,he⟩
  let s : ∀ k, X k := Nat.rec (motive := X)
    ⟨SubgroupJet.firstSystem v,SubgroupJet.first hv,hw.torus_first⟩
    (fun k u => (hs k u).choose)
  have he (k m i : ℕ) (hm : k ≤ m) (hi : i < k+2) :
      (s m).val i = (s k).val i := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact ((hs m (s m)).choose_spec i (by omega)).trans ih
  let q (i : ℕ) := (s i).val i
  have hq (k i : ℕ) (hi : i < k+2) : q i = (s k).val i := by
    rcases le_total k i with h|h
    · exact he k i i h hi
    · exact (he i k i h (by omega)).symm
  have hj (n : ℕ) : SubgroupJet B n q := by
    have hu := (s n).property.1
    refine ⟨fun x => by rw [hq n 0 (by omega),hu.zero],?_,?_,?_⟩
    · intro i hi
      rw [hq n i (by omega),hu.one i (by omega)]
    · intro i hi x y
      rw [hq n i (by omega),hu.mul i (by omega)]
      refine Finset.sum_congr rfl fun u hum => ?_
      have := Finset.mem_antidiagonal.mp hum
      rw [hq n u.1 (by omega),hq n u.2 (by omega)]
    · intro i hi x hx
      rw [hq n i (by omega),hu.vanishes i (by omega) x hx]
  have hw' (n : ℕ) : T.JetWeight a n q := by
    intro i hi t x
    rw [hq n i (by omega),(s n).property.2 i (by omega)]
  exact ⟨⟨q,hj,hw'⟩,hq 0 1 (by decide)⟩

end BorelLift

end
end PhaseTwo.ManuscriptBound
