import PhaseTwo.ManuscriptDetectBase
import PhaseTwo.ManuscriptEarlyFormsRootLift
import PhaseTwo.ManuscriptEarlyFormsDense
import PhaseTwo.ManuscriptBoundRootRegular
import CharTwo.LocalTorusOpposite

/-!
# Equivariant curves at a torus before choosing a flag

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r p : ℕ} {π : Symbol.Action K (G.Point K) V}

open PhaseTwo.Manuscript
variable [Infinite K] {a : Lattice r} {v : G.lie} {n : ℕ} {q : ℕ → A →ₗ[K] K}
    (T : G.Torus r)
theorem lift_weight (sm : G.Smooth) (sep : G.separating)
    (hn : 0 < n) (hq : SubgroupJet (⊤ : Subgroup (G.Point K)) n q) (hw : T.JetWeight a n q) :
    ∃ p, SubgroupJet (⊤ : Subgroup (G.Point K)) (n+1) p ∧ T.JetWeight a (n+1) p ∧
      ∀ i, i < n → p i = q i := by
  obtain ⟨p,hp,hl⟩ := Forms.lift_coefficients sm sep hn hq
  have hw' : T.JetWeight a n p := by
    intro i hi t x
    rw [hl i hi,hw i hi]
  exact ⟨_,T.projectJet_jet le_top hp hw' hn,T.projectJet_weight _ _ _,T.projectJet_eq hw hl⟩

theorem formal (sm : G.Smooth) (sep : G.separating) (hw : T.Weight a v) :
    ∃ f : T.FormalPath ⊤ a, f.q 1 = v.val.lin := by
  have hv : v ∈ subgroupLie (⊤ : Subgroup (G.Point K)) := by
    intro x hx
    have he : x = 0 := sep fun g => (hx g trivial).trans (map_zero _).symm
    rw [he,map_zero]
  let X := fun k : ℕ => {p : ℕ → A →ₗ[K] K //
    SubgroupJet (⊤ : Subgroup (G.Point K)) (k+2) p ∧ T.JetWeight a (k+2) p}
  have hs (k : ℕ) (p : X k) : ∃ u : X (k+1), ∀ i, i < k+2 → u.val i = p.val i := by
    obtain ⟨f,hf,hw',he⟩ := lift_weight T sm sep (by omega : 0 < k+2) p.property.1 p.property.2
    exact ⟨⟨f,hf,hw'⟩,he⟩
  let s : ∀ k, X k := Nat.rec (motive := X)
    ⟨SubgroupJet.firstSystem v,SubgroupJet.first hv,hw.torus_first⟩
    (fun k u => (hs k u).choose)
  have he (k m i : ℕ) (hm : k ≤ m) (hi : i < k+2) :
      (s m).val i = (s k).val i := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact ((hs m (s m)).choose_spec i (by omega)).trans ih
  let q := fun i => (s i).val i
  have hq (k i : ℕ) (hi : i < k+2) : q i = (s k).val i := by
    rcases le_total k i with h|h
    · exact he k i i h hi
    exact (he i k i h (by omega)).symm
  refine ⟨⟨q,?_,?_⟩,hq 0 1 (by decide)⟩
  · intro n
    have hu := (s n).property.1
    refine ⟨fun x => by rw [hq n 0 (by omega),hu.zero],?_,?_,?_⟩
    · intro i hi
      rw [hq n i (by omega),hu.one i (by omega)]
    · intro i hi x y
      rw [hq n i (by omega),hu.mul i (by omega)]
      refine Finset.sum_congr rfl fun u hum => ?_
      have := Finset.mem_antidiagonal.mp hum
      rw [hq n u.1 (by omega),hq n u.2 (by omega)]
    intro i hi x hx
    rw [hq n i (by omega),hu.vanishes i (by omega) x hx]
  intro n i hi t x
  rw [hq n i (by omega),(s n).property.2 i (by omega)]

def weightPath (T : G.Torus r) (sm : G.Smooth) (sep : G.separating) (ha : a ≠ 0) (hw : T.Weight a v) :
    T.WeightPath a v := by
  let h := formal T sm sep hw
  exact ⟨h.choose.path ha,h.choose.scaled ha,fun b => by rw [h.choose.coeff,h.choose_spec]⟩

end
end PhaseTwo.ManuscriptOpposition
