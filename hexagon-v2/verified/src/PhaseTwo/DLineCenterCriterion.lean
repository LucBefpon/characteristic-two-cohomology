import PhaseTwo.DLineCentral

/-! # A criterion for factorization through the center of a subgroup scheme -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


variable {B : Type} [CommRing B] [Algebra K B] {D : AffineGroup K B}
    (f : D.Hom G) (U : G.SubgroupEquations)

def Centralizes : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (g : G.Point R), g ∈ U.points R →
    ∀ p : D.Point R, g * f.point p * g⁻¹ = f.point p

def EmbedsCentrally : Prop :=
  ∃! u : D.Hom U.scheme, U.incl.comp u = f ∧ u.ClosedImmersion ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (p : D.Point R),
      u.point p ∈ Subgroup.center (U.scheme.Point R)

theorem center_criterion (hc : f.ClosedImmersion) (hd : D.separating)
    (hi : ∀ p : D.Point K, f.point p ∈ U.points K) :
    EmbedsCentrally f U ↔ Centralizes f U := by
  constructor
  · rintro ⟨u,⟨hu,_,h⟩,_⟩ R _ _ g hg p
    rw [← U.range] at hg
    obtain ⟨v,rfl⟩ := hg
    have e := Subgroup.mem_center_iff.mp (h R p) v
    rw [← hu]
    change U.incl.point v * U.incl.point (u.point p) * _ = U.incl.point (u.point p)
    rw [← map_mul,e,map_mul,mul_inv_cancel_right]
  intro h
  have hf : f.point D.generic ∈ (U.incl.point (R := B)).range := by
    rw [U.range,U.test]
    intro a ha
    change f.pull a = 0
    apply hd
    intro p
    rw [map_zero,← Hom.point_eval]
    exact (U.test K _).mp (hi p) ha
  obtain ⟨u,hu,huniq⟩ := U.immersion.factor f hf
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


end
end PhaseTwo.DLine
