import PhaseTwo.ManuscriptEarlyFormsParameter
import CharTwo.SymbolJetAverage
import CharTwo.SymbolFormalPath
import CharTwo.SymbolPolynomialPath

/-! # Integrating adjoint weight vectors in a smooth ambient group -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

open Symbol.Jets
variable [Infinite L] {a : D.P} {v : H.lie} {n : ℕ} {q : ℕ → B →ₗ[L] L}

omit [Infinite L] in
theorem lift_coefficients (sm : H.Smooth) (sep : H.separating) (hn : 0 < n)
    (h : SubgroupJet (⊤ : Subgroup (H.Point L)) n q) :
    ∃ p, SubgroupJet (⊤ : Subgroup (H.Point L)) (n+1) p ∧ ∀ i, i < n → p i = q i := by
  obtain ⟨f,hf⟩ := sm (truncate L (B := L) n) (truncate_surjective _) (truncate_kernel hn)
    (h.atField L).eval
  let p := fun i => (read L L (n+1) i).comp f.toLinearMap
  have hp (i : ℕ) (hi : i < n) : p i = q i := by
    apply LinearMap.ext
    intro x
    change read L L (n+1) i (f x) = _
    rw [← read_truncate hi,← AlgHom.comp_apply,hf,h.read_atField L i hi,
      Algebra.algebraMap_self_apply]
  refine ⟨p,⟨fun x => by rw [hp 0 hn,h.zero],?_,?_,?_⟩,hp⟩
  · intro i hi
    change read L L (n+1) i (f 1) = _
    rw [map_one,read_one hi]
  · intro i hi x y
    change read L L (n+1) i (f (x*y)) = _
    rw [map_mul,read_mul hi]
    rfl
  intro i _ x hx
  have hz : x = 0 := sep fun g => (hx g trivial).trans (map_zero _).symm
  rw [hz,map_zero]

theorem lift_weight (E : D.Data) (sm : H.Smooth) (sep : H.separating)
    (hn : 0 < n) (hq : SubgroupJet (⊤ : Subgroup (H.Point L)) n q) (hw : D.JetWeight a n q) :
    ∃ p, SubgroupJet (⊤ : Subgroup (H.Point L)) (n+1) p ∧ D.JetWeight a (n+1) p ∧
      ∀ i, i < n → p i = q i := by
  obtain ⟨p,hp,hl⟩ := lift_coefficients sm sep hn hq
  have hw' : D.JetWeight a n p := by
    intro i hi t x
    rw [hl i hi,hw i hi]
  exact ⟨_,E.projectJet_jet le_top hp hw' hn,E.projectJet_weight _ _ _,E.projectJet_eq hw hl⟩

theorem formal (E : D.Data) (sm : H.Smooth) (sep : H.separating) (hw : D.T.Weight a v) :
    ∃ f : D.FormalPath ⊤ a, f.q 1 = v.val.lin := by
  have hv : v ∈ subgroupLie (⊤ : Subgroup (H.Point L)) := by
    intro x hx
    have he : x = 0 := sep fun g => (hx g trivial).trans (map_zero _).symm
    rw [he,map_zero]
  let X := fun k : ℕ => {p : ℕ → B →ₗ[L] L //
    SubgroupJet (⊤ : Subgroup (H.Point L)) (k+2) p ∧ D.JetWeight a (k+2) p}
  have hs (k : ℕ) (p : X k) : ∃ u : X (k+1), ∀ i, i < k+2 → u.val i = p.val i := by
    obtain ⟨f,hf,hw',he⟩ := lift_weight E sm sep (by omega : 0 < k+2) p.property.1 p.property.2
    exact ⟨⟨f,hf,hw'⟩,he⟩
  let s : ∀ k, X k := Nat.rec (motive := X)
    ⟨SubgroupJet.firstSystem v,SubgroupJet.first hv,hw.first⟩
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

theorem integrate (E : D.Data) (sm : H.Smooth) (sep : H.separating)
    (hs : E.RootSupport) (hr : E.NoDouble) (ha : a ∈ E.signedRoots) (hw : D.T.Weight a v) :
    ∃ p : D.Parameter a, Parameter.vector p = v := by
  obtain ⟨f,hf⟩ := formal E sm sep hw
  have hn := E.signedRoot_ne ⟨a,ha⟩
  have h := f.scaled E hn
  refine ⟨h.parameter hs hr ha,?_⟩
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [Parameter.vector_apply,h.parameter_path,f.coeff,hf]

end
end PhaseTwo.Manuscript.Forms
