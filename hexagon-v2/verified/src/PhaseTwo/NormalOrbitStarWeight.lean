import PhaseTwo.NormalOrbitStarTest
import PhaseTwo.InducedHom
import PhaseTwo.CartanStarTop

/-! # Characterization of the highest weight after extending a costandard module -/
namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open NormalSplit
variable {K A M L : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    (V : H.Representation M) [Field L] [Algebra K L]

variable {F : (H.extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus K F.rank).Hom H}

def Weight (F : (H.extendField L).Flag) (a : F.P) (x : L ⊗[K] M) : Prop :=
  ∀ t, test V L (F.T.τ t) x = (character a t : L) • x

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : H.Reductive) (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    {a b : F.P}
    {U : H.Representation (induced d a)}
    (hU : U.TestMap H.leftRegular.rep (induced d a).subtype)

include red hs hU
theorem induced_eigen (b : F.P) (x : L ⊗[K] induced d a) :
    Weight U F b x ↔ sections d a x ∈ d.weights.eig (inducedAct d.weights a) b := by
  rw [Weight,← Induced.onPoints ((H.extendField L).separating_of_smooth
    (red.extendField L).smooth),d.eig_iff,Induced.onPoints]
  apply forall_congr'
  intro t
  rw [test_apply,← sections_act hU,← map_smul]
  exact (sections_equiv hs red d a).injective.eq_iff.symm

theorem induced_highest (ha : d.Dominant a) :
    ∃ x : L ⊗[K] induced d a, x ≠ 0 ∧ Weight U F a x := by
  let f := Highest.principalMinor (red.extendField L) F d a ha
  have hm := Highest.principalMinor_spec (red.extendField L) F d a ha
  let z : d.nabla a := ⟨(H.extendField L).regular f, d.mem_inducedSpace.mp
    (hm.induced ((H.extendField L).separating_of_smooth (red.extendField L).smooth))⟩
  obtain ⟨x,hx⟩ := sections_onto hs red d a z
  refine ⟨x,?_,(induced_eigen red hs hU a x).mpr ?_⟩
  · intro h
    have h0 : z = 0 := by rw [← hx,h,map_zero]
    have h1 : z.val 1 = 1 := hm.norm
    rw [h0] at h1
    exact zero_ne_one h1
  rw [hx,← Induced.onPoints ((H.extendField L).separating_of_smooth
    (red.extendField L).smooth),d.eig_iff,Induced.onPoints]
  intro t
  apply Subtype.ext
  funext g
  have h := Highest.principalMinor_left_torus (red.extendField L) F d ha t
  have he := congrArg (fun y => (H.extendField L).regular y g) h
  rw [regular_left,map_smul,Pi.smul_apply] at he
  exact he

theorem induced_top {x : L ⊗[K] induced d a}
    (hx : x ≠ 0) (hw : Weight U F b x) (hh : d.height a ≤ d.height b) : b = a := by
  exact CartanStar.section_maximal (d.orderSectionData (red.extendField L))
    ((induced_eigen red hs hU b x).mp hw)
      (fun h => hx ((sections_equiv hs red d a).injective (h.trans (map_zero _).symm))) hh

end
end PhaseTwo.NormalOrbit
