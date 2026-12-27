import PhaseTwo.KernelFieldClosed
import PhaseTwo.KernelFieldSquares

/-! # Factorization of a canonical line through both full scheme stabilizers -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)
open DLine

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem embedding_criterion {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B}
    (f : D.Hom G) (U : G.SubgroupEquations) (hc : f.ClosedImmersion)
    (hi : f.point D.generic ∈ U.points B) : EmbedsCentrally f U ↔ Centralizes f U := by
  constructor
  · rintro ⟨u,⟨hu,_,h⟩,_⟩ R _ _ g hg p
    rw [← U.range] at hg
    obtain ⟨v,rfl⟩ := hg
    have e := Subgroup.mem_center_iff.mp (h R p) v
    rw [← hu]
    change U.incl.point v * U.incl.point (u.point p) * _ = U.incl.point (u.point p)
    rw [← map_mul,e,map_mul,mul_inv_cancel_right]
  intro h
  rw [← U.range] at hi
  obtain ⟨u,hu,huniq⟩ := U.immersion.factor f hi
  refine ⟨u,⟨hu,?_,?_⟩,fun v hv => huniq v hv.1⟩
  · rw [← hu] at hc
    intro b
    obtain ⟨a,ha⟩ := hc b
    exact ⟨U.incl.pull a,ha⟩
  intro R _ _ p
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply U.immersion.injective
  rw [map_mul,map_mul]
  have hg : U.incl.point g ∈ U.points R := by
    rw [← U.range]
    exact ⟨g,rfl⟩
  have he := h R _ hg p
  rw [← hu] at he
  exact mul_inv_eq_iff_eq_mul.mp he

theorem line_in_group (φ : (additiveLine K).Hom G)
    (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R) :
    φ.point p ∈ (GroupStab red (value φ 1)).points R := by
  apply (involution_stabilizer_test _ _ red.smooth _).mpr
  let q := base R (linePoint K (1 : K))
  change φ.point p * φ.point q * _ = φ.point q
  have h : p*q = q*p := by
    rw [← linePoint_eval p,← linePoint_eval q,← linePoint_add,add_comm,linePoint_add]
  rw [← map_mul,h,map_mul,mul_inv_cancel_right]

include hφ
theorem line_in_lie (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R) :
    φ.point p ∈ (LieStab red x).points R := by
  have hi : φ.point (additiveLine K).generic ∈ (LieStab red x).points K[X] := by
    rw [reduced_points red (value_one red x hφ)]
    exact line_in_group red φ K[X] _
  have h := (LieStab red x).extend p.eval _ hi
  exact h

theorem factors (hx : x.val ≠ 0) :
    (∃! u : (additiveLine K).Hom (LieStab red x).scheme,
      (LieStab red x).incl.comp u = φ ∧ u.ClosedImmersion) ∧
    (∃! u : (additiveLine K).Hom (GroupStab red (value φ 1)).scheme,
      (GroupStab red (value φ 1)).incl.comp u = φ ∧ u.ClosedImmersion) := by
  have aux (U : G.SubgroupEquations) (h : φ.point (additiveLine K).generic ∈ U.points K[X]) :
      ∃! u : (additiveLine K).Hom U.scheme, U.incl.comp u = φ ∧ u.ClosedImmersion := by
    rw [← U.range] at h
    obtain ⟨u,hu,huniq⟩ := U.immersion.factor φ h
    refine ⟨u,⟨hu,?_⟩,fun v hv => huniq v hv.1⟩
    intro b
    obtain ⟨a,ha⟩ := line_closed red x hφ hx b
    exact ⟨U.incl.pull a,by rw [← hu] at ha; exact ha⟩
  exact ⟨aux _ (line_in_lie red x hφ _ _),aux _ (line_in_group red φ _ _)⟩

end
end PhaseTwo.KernelField
