import PhaseTwo.OrbitFieldStabilizerMatch
import PhaseTwo.OrbitFieldStabilizerRank

/-! # Independent representatives, scalar extension, and differential ranks -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitField
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
variable {p : Null G} {q : Invol G} (h : Match red p q)

theorem match_scalar (E : Type) [Field E] [Algebra K E] [CharP E 2] :
    Match (red.extendField E) (extendNull red E p) (extendGroup E q) ↔ Match red p q := by
  let D := AlgebraicClosure E
  let := Algebra.compHom D (algebraMap K E)
  let := IsScalarTower.of_compHom K E D
  obtain ⟨z,ho⟩ := over E red (extendNull red D p)
  have hp := cone_form red (L := D) p
  have hz := (ho.cone_iff _).mp hp
  rw [cone_map] at hz
  have he := ho.group_iff (groupIdealAt red q)
  rw [group_map] at he
  constructor
  · intro h
    apply forms_match red (x := extendNull red D p)
    refine ⟨hp,he.mpr ?_⟩
    rw [← show _ = groupIdealAt _ _ from h]
    exact hz.partner
  intro h
  exact forms_match _ ⟨hz,he.mp (match_forms red h).group⟩

include h

theorem matched_rank : coneRank red p = groupRank red q := by
  let L := AlgebraicClosure K
  let z := extendNull red L p
  let u := expPoint (red.extendField L) z
  have hc := (match_iff red (L := L)).mp h
  rw [← cone_rank_scalar red L,← group_rank_scalar red L]
  exact (Rep.orbit_differential_rank (red.extendField L) z).symm.trans
    (Rep.involution_rank_conjugate (red.extendField L).smooth u.property
      (extendGroup L q).property hc)

theorem matched_kernels :
    finrank K (G.model.ad p.val).ker = finrank K (diffOp q.val).ker := by
  have he := cone_rank_plus red p
  rw [matched_rank red h,← group_rank_plus red q] at he
  exact Nat.add_left_cancel he

theorem matched_differential (g k : G.Point K) :
    finrank K (OrbitRank.differential ((G.coneAction red.smooth).orbitAt (atNull p)) g.eval).range =
      finrank K (OrbitRank.differential ((G.involutionAction red.smooth).orbitAt
        (involutionEval q.val q.property)) k.eval).range := by
  rw [OrbitRank.differential_group,OrbitRank.differential_group]
  exact matched_rank red h

theorem matched_models {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {π : G.Cone →ₐ[K] B}
    {Y : G.AlgebraAction C} {y : C →ₐ[K] K} {ρ : G.Involutions →ₐ[K] C}
    (m : Orbit.Model (G.coneAction red.smooth) (atNull p) X x π)
    (n : Orbit.Model (G.involutionAction red.smooth) (involutionEval q.val q.property) Y y ρ)
    (g k : G.Point K) :
    finrank K (OrbitRank.differential (X.orbitAt x) g.eval).range =
      finrank K (OrbitRank.differential (Y.orbitAt y) k.eval).range :=
  (model_differential m g).trans ((matched_rank red h).trans (model_differential n k).symm)

theorem independent_fields (E D : Type) [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra K D] [CharP D 2]
    (g : (G.extendField E).Point E) (k : (G.extendField D).Point D) :
    finrank E (OrbitRank.differential (((G.extendField E).coneAction
      (red.extendField E).smooth).orbitAt (atNull (extendNull red E p))) g.eval).range =
    finrank D (OrbitRank.differential (((G.extendField D).involutionAction
      (red.extendField D).smooth).orbitAt
        (involutionEval (extendGroup D q).val (extendGroup D q).property)) k.eval).range := by
  rw [OrbitRank.differential_group,OrbitRank.differential_group]
  exact (cone_rank_scalar red E p).trans ((matched_rank red h).trans (group_rank_scalar red D q).symm)

end
end PhaseTwo.OrbitFieldStabilizer

