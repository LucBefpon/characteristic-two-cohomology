import PhaseTwo.ManuscriptBoundDataMotion
import CharTwo.PerpCascade
import PhaseTwo.ManuscriptPicardNormal

/-! # Corollary 10.3, existence of the index data for any flag -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

open PhaseTwo.ManuscriptPicard.Unipotent
variable [IsAlgClosed K] [Algebra.FiniteType K A]

namespace BorelLift

variable (F : G.Flag)

theorem positive_set : ∃ R : Finset F.P, ∀ a, a ∈ R ↔ F.PositiveRoot a := by
  classical
  refine ⟨(adSupport F.T).filter F.PositiveRoot,fun a => ?_⟩
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,v,_,hn,hw⟩
  exact weight_mem F.T hw hn

/-- All the positive tangent weights share one strictly positive
integral functional, and each has a reflection in the normalizer. -/
theorem chamber [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hc : F.T.SelfCentralizing) :
    ∃ l : F.P →+ ℤ, ∀ a, F.PositiveRoot a → 0 < l a ∧ ∃ y, F.Coroot a y := by
  obtain ⟨W,π,n,b,⟨M⟩⟩ := Torus.MatrixModel.exists_model G G.separating_of_reduced
  let := Module.Finite.of_basis b
  obtain ⟨E,hE,H⟩ := M.flag_orbit
  let := H.finite
  obtain ⟨x,hx,hn,hb⟩ := H.fixed F.negative.1
  obtain ⟨i,hi⟩ := F.T.line_eigen (F.T.split_regular H.regular) hn (F.torus_minus.trans hb)
  let l : F.P →+ ℤ := {
    toFun a := -F.normalPair a i
    map_zero' := by simp [Flag.normalPair]
    map_add' := fun a b => by rw [F.normalPair_add,neg_add] }
  refine ⟨l,fun a ha => ?_⟩
  obtain ⟨P,hp,hm⟩ := moves p H hx hn hb ha
  change 0 < -F.normalPair a i ∧ _
  rw [neg_pos,F.normalPair_symm]
  exact positive_coroot M hc hE H hx hn (F.T.test_eig_iff.mpr hi) ha.1 hp hm

end BorelLift

/-- Construct the indexing data used in the unipotent-variety argument
from the flag and self-centralization, in arbitrary positive characteristic. -/
theorem data_exists (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : SmoothConnected G) (F : G.Flag) (hc : F.T.SelfCentralizing) : Nonempty F.Data := by
  let := hs.domain p
  obtain ⟨l,hpos⟩ := BorelLift.chamber F p hc
  obtain ⟨R,hR⟩ := BorelLift.positive_set F
  have hy (a : F.P) : ∃ y : F.Y, a ∈ R → F.Coroot a y := by
    by_cases ha : a ∈ R
    · obtain ⟨y,he⟩ := (hpos a ((hR a).mp ha)).2
      exact ⟨y,fun _ => he⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose Y hY using hy
  obtain ⟨C,hC⟩ := Lattice.cascade_exists (S := R) (Y := Y) l
    (fun a ha => (hpos _ ((hR a).mp ha)).1)
    (fun a ha => by rw [(hY a ha).1];decide)
  obtain ⟨g,hg,he⟩ := (adjust hc).borel _ _ F.positive F.negative F.torus_plus F.torus_minus
  obtain ⟨w,hw,_⟩ := F.normalizer_action hg
  exact ⟨R,hR,Y,hY,w,⟨g,he,hw⟩,C,hC⟩

end
end PhaseTwo.ManuscriptBound
