import PhaseTwo.ManuscriptSteinbergSelfFinite
import CharTwo.LocalTorusOrder
import CharTwo.SymbolFaithful

/-! # An element detecting the full torus centralizer -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsAlgClosed K] [Algebra.FiniteType K A] {r : ℕ}

/-- In odd characteristic one 2-power point detects the full
centralizer of the torus on ground-field points. -/
theorem test_element (hodd : (-1 : Kˣ) ≠ 1) (T : G.Torus r) :
    ∃ k : ℕ, ∃ t : TorusPoints K r, t^(2^k : ℕ) = 1 ∧
      ∀ y, Commute (T.τ t) y → ∀ u, Commute (T.τ u) y := by
  obtain ⟨W,ρ,hW,hr,hi⟩ := G.finite_faithful
  let s := T.split_regular hr
  obtain ⟨S,hS⟩ := T.indices_finite s
  obtain ⟨k,t,ht,hs⟩ := binary_point hodd S
  have hw (i) (x : W) (v) : ρ (T.τ v) (s.proj i x) = (character i v : K) • s.proj i x :=
    T.test_eig_iff.mp (s.weight_proj i x) v
  refine ⟨k,t,ht,fun y hy u => hi ?_⟩
  rw [map_mul,map_mul]
  apply LinearMap.ext
  intro x
  rw [← s.sum_proj x,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hw,map_smul]
  by_cases hz : s.proj i x = 0
  · rw [hz,map_zero,map_zero,smul_zero]
  let v := ρ y (s.proj i x)
  have he : ρ (T.τ t) v = (character i t : K) • v := by
    dsimp only [v]
    rw [← mul_apply_eq_comp,← map_mul,hy.eq,map_mul,mul_apply_eq_comp,hw,map_smul]
  change ρ (T.τ u) v = (character i u : K) • v
  rw [← s.sum_proj v,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hn : s.proj j v = 0
  · rw [hn,map_zero,smul_zero]
  have hh := s.torus_proj (t := T.τ t) ⟨t,rfl⟩ j v
  change s.proj j (ρ (T.τ t) v) = T.χ j (T.τ t) • s.proj j v at hh
  rw [he,map_smul,T.χ_apply] at hh
  have hij : i = j := hs (hS i x hz) (hS j v hn) (Units.ext (smul_left_injective K hn hh))
  rw [hw,hij]

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
