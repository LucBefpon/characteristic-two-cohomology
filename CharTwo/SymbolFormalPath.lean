import CharTwo.SymbolJetAverage

/-!
# Equivariant formal paths in a connected subgroup

Starting from an actual tangent vector in a given weight space,
a sequence of compatible finite lifts supplies one coefficient
system valid to every order.
-/
namespace CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {a : F.P} {B : Subgroup (G.Point K)}

structure FormalPath (F : G.Flag) (B : Subgroup (G.Point K)) (a : F.P) where
  q : ℕ → A →ₗ[K] K
  jet : ∀ n, SubgroupJet B n q
  weight : ∀ n, F.JetWeight a n q

namespace Data
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data)
include d

theorem formalPath (hb : F.T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    {v : G.lie} (hv : v ∈ subgroupLie B) (hw : F.T.Weight a v) :
    ∃ f : F.FormalPath B a, f.q 1 = v.val.lin := by
  let X (k : ℕ) := {p : ℕ → A →ₗ[K] K //
    SubgroupJet B (k+2) p ∧ F.JetWeight a (k+2) p}
  have hs (k : ℕ) (p : X k) : ∃ u : X (k+1), ∀ i, i < k+2 → u.val i = p.val i := by
    obtain ⟨f,hf,hw',he⟩ := d.lift_weight hb hc (by omega : 0 < k+2) p.property.1 p.property.2
    exact ⟨⟨f,hf,hw'⟩,he⟩
  let s : ∀ k, X k := Nat.rec (motive := X)
    ⟨SubgroupJet.firstSystem v,SubgroupJet.first hv,hw.first⟩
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
  have hw' (n : ℕ) : F.JetWeight a n q := by
    intro i hi t x
    rw [hq n i (by omega),(s n).property.2 i (by omega)]
  exact ⟨⟨q,hj,hw'⟩,hq 0 1 (by decide)⟩

end Data
end
end CharTwo.AffineGroup.Flag
