import PhaseTwo.ManuscriptIdealConductor
import PhaseTwo.ManuscriptIdealSource

/-!
# A highest multiplier in the ordinary coordinate ring
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

open PhaseTwo.Manuscript
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem highest_in (red : G.Reductive) (d : F.Data)
    {S : Submodule K C} (hs : Symbol.Weights.Stable Y.rep.onPoints S)
    {x : C} (hx : x ∈ S) (hne : x ≠ 0) :
    ∃ (a : F.P) (y : C), y ∈ S ∧ y ≠ 0 ∧ d.weights.Highest Y.rep.onPoints a y := by
  obtain ⟨s,he⟩ := Manuscript.Hull.value_support d Y.rep x
  let T := s.filter fun a => ∃ g, Manuscript.Hull.value d Y.rep a g x ≠ 0
  have hm (a : F.P) (g : G.Point K) (ha : Manuscript.Hull.value d Y.rep a g x ≠ 0) :
      a ∈ T := Finset.mem_filter.mpr ⟨Classical.byContradiction fun h => ha (he a h g),g,ha⟩
  have ht : T.Nonempty := by
    by_contra h
    apply hne
    apply (d.split Y.rep).zero_of_proj
    intro a
    by_contra ha
    refine h ⟨a,hm a 1 ?_⟩
    rwa [Manuscript.Hull.value,LinearMap.comp_apply,inv_one,map_one,one_apply_eq_self]
  obtain ⟨a,ha,hmax⟩ := T.exists_max_image d.height ht
  obtain ⟨g,hg⟩ := (Finset.mem_filter.mp ha).2
  have hw : x ∈ d.W Y.rep (d.height a) := by
    intro u b hb
    by_contra h
    apply (not_le.mpr hb) (hmax b (hm b u⁻¹ ?_))
    rwa [Manuscript.Hull.value,LinearMap.comp_apply,inv_inv]
  refine ⟨a,_,?_,hg,(Manuscript.Hull.highest_iff red).mp (Manuscript.Hull.value_highest hw g)⟩
  exact (d.split Y.rep).proj_mem (fun t _ => hs t) (hs g⁻¹ x hx) a

theorem multiplier (red : G.Reductive) (d : F.Data) (hi : Normalizes X Y i) :
    ∃ (a : F.P) (y : C), y ≠ 0 ∧ d.weights.Highest Y.rep.onPoints a y ∧
      y ∈ i.range ∧ ∀ z, y*z ∈ i.range := by
  obtain ⟨x,hx,hne⟩ := nonzero hi
  obtain ⟨a,y,hy,hn,hh⟩ := highest_in red d (stable hi.equivariant) hx hne
  exact ⟨a,y,hn,hh,by simpa only [mul_one] using hy 1,hy⟩

end
end PhaseTwo.ManuscriptIdeal
