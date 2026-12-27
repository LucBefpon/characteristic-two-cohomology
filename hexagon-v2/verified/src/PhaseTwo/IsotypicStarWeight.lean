import PhaseTwo.IsotypicStarTest
import PhaseTwo.InducedHom
import PhaseTwo.CartanStarTop

/-! # Characterization of the highest weight after extending a costandard module -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic FrobeniusAction
variable {K A M L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    (V : H.frobeniusTwist.Representation M) [Field L] [Algebra K L]

variable {F : (H.extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus K F.rank).Hom H.frobeniusTwist}

def Weight (F : (H.extendField L).Flag) (a : F.P) (x : L ⊗[K] M) : Prop :=
  ∀ t, test V L (F.T.τ t) x = (character a t : L)^2 • x

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : H.Reductive) (hs : UpperField.Matches F ρ)
    {a b : F.P}
    {U : H.frobeniusTwist.Representation (GroundSection.induced d a)}
    (hU : U.TestMap H.frobeniusTwist.leftRegular.rep (GroundSection.induced d a).subtype)

theorem induced_eigen (p : GroundFiltration.Form U
    (Induced.rep ((H.extendField L).separating_of_smooth
      (red.extendField L).smooth) d.weights a)) (b : F.P) (f : d.nabla a) :
    Weight U F b (p.e f) ↔ f ∈ d.weights.eig (inducedAct d.weights a) b := by
  rw [Weight,← Induced.onPoints ((H.extendField L).separating_of_smooth
    (red.extendField L).smooth),d.eig_iff]
  apply forall_congr'
  intro t
  rw [test_apply,← Hom.scalarExtension_point L,← p.act,← p.smul]
  exact p.e.injective.eq_iff

include red hs hU
theorem induced_highest (ha : d.Dominant a) :
    ∃ x : L ⊗[K] GroundSection.induced d a, x ≠ 0 ∧ Weight U F a x := by
  obtain ⟨p⟩ := InducedHom.exists_form red hs d hU
  let f := Highest.principalMinor (red.extendField L) F d a ha
  have hm := Highest.principalMinor_spec (red.extendField L) F d a ha
  let z : d.nabla a := ⟨(H.extendField L).regular f, d.mem_inducedSpace.mp
    (hm.induced ((H.extendField L).separating_of_smooth (red.extendField L).smooth))⟩
  refine ⟨p.e z,?_,(induced_eigen red p a z).mpr ?_⟩
  · intro h
    have h0 : z = 0 := p.e.injective (h.trans (map_zero p.e).symm)
    have h1 : z.val 1 = 1 := hm.norm
    rw [h0] at h1
    exact zero_ne_one h1
  rw [← Induced.onPoints ((H.extendField L).separating_of_smooth
    (red.extendField L).smooth),d.eig_iff,Induced.onPoints]
  intro t
  apply Subtype.ext
  funext g
  have h := Highest.principalMinor_left_torus (red.extendField L) F d ha t
  have he := congrArg (fun y => (H.extendField L).regular y g) h
  rw [regular_left,map_smul,Pi.smul_apply] at he
  exact he

theorem induced_top {x : L ⊗[K] GroundSection.induced d a}
    (hx : x ≠ 0) (hw : Weight U F b x) (hh : d.height a ≤ d.height b) : b = a := by
  obtain ⟨p⟩ := InducedHom.exists_form red hs d hU
  obtain ⟨f,rfl⟩ := p.e.surjective x
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  exact CartanStar.section_maximal (r.sectionData hr (red.extendField L))
    ((induced_eigen red p b f).mp hw) (fun h => hx (by rw [h,map_zero])) hh

end
end PhaseTwo.IsotypicStar
