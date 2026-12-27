import EveSpinProduct
import EveSpinOpposite

/-! Compare both the Levi Borel and the standard product, on the original
torus. The product is an equality upstairs, prior to any Borel match. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open CharTwo.AstraSprint.Levi
variable {B₀ : Type} [CommRing B₀] [Algebra K B₀] {L : AffineGroup K B₀}
  {JL : L.Flag} {dL : JL.Data} {ι : L.Hom G} {e : JL.P ≃ₗ[ℤ] J.P} {w : J.P ≃ₗ[ℤ] J.P}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable {u : Fin n → J.P} {g : G.Point K}

theorem Slots.levi (h : Slots π J.T o u) (hp : RootPosition d ι dL e w) :
    Slots (π.comp ι) JL.T o (alongLevi e u) := by
  intro t i b
  change (toMatrix (π.point (ι.point (JL.T.τ t)))).mulVec _ = _
  rw [hp.matches,h,character_pull]
  split <;> simp only [alongLevi,map_neg,LinearEquiv.coe_coe]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B₀]

/-- The chamber in RootPosition really is the intersection chamber.
For the reverse inclusion, the middle normalizer in the Levi Bruhat
decomposition has ambient label 1. -/
theorem levi_borel (red : G.Reductive) (redL : L.Reductive) (hp : RootPosition d ι dL e w) :
    JL.plus.map (ι.point (R := K)) = J.plus ⊓ (ι.point (R := K)).range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨positive_map red redL hp hx,x,rfl⟩
  rintro _ ⟨hx,⟨x,rfl⟩⟩
  refine ⟨x,?_,rfl⟩
  obtain ⟨b,hb,z,v,hz,c,hc,he⟩ := bruhat redL JL dL x
  have ho : OpenAt J 1 := by
    refine ⟨1,by simp,fun y hy _ => ?_⟩
    obtain ⟨t,ht⟩ := isConj_iff.mp hy
    refine ⟨1,J.plus.one_mem,?_⟩
    rw [← ht]
    simp
  have H : OpenCell J 1 (ι.point z) := by
    refine ⟨(ι.point x)⁻¹ * ι.point b,J.plus.mul_mem (J.plus.inv_mem hx)
      (positive_map red redL hp hb),ι.point c,positive_map red redL hp hc,?_⟩
    rw [mul_assoc,mul_assoc,← mul_assoc (ι.point b),← map_mul,← map_mul,← he,inv_mul_cancel]
    exact ⟨IsConj.refl _,ho⟩
  have hv := open_cell_unique red d (hp.matches.push (w := v) hz)
    (v := LinearEquiv.refl ℤ _) Implements.one H (open_cell_self ho)
  have hv' : v = LinearEquiv.refl ℤ _ := by
    ext a : 1
    apply e.injective
    simpa only [LinearEquiv.trans_apply,e.symm_apply_apply,LinearEquiv.refl_apply] using
      DFunLike.congr_fun hv (e a)
  rw [hv'] at hz
  rw [he]
  exact JL.plus.mul_mem (JL.plus.mul_mem hb (JL.torus_plus (torus_of_id redL dL hz))) hc

omit [Algebra.FiniteType K A] in
theorem Normalized.product (h : Slots π J.T o u) (h₂ : Axes u)
    (a : Axis π) (hg : Swaps r (toMatrix (π.point g))) (redL : L.Reductive)
    (hp : RootPosition d ι dL e w)
    (hc : dL.cascade = rootsOfBlocks (alongLevi e u) (indices n r)) (hr : r ≤ n)
    (he : alt = true → Even r) {p : dL.CascadeParameters}
    (hv : Normalized π ι o (alongLevi e u) p) : ι.point p.n = g := by
  apply swaps_unique a _ hg
  exact (h.levi hp).normalized_product (h₂.pull e) redL p (fun t => hv t) hc hr he

theorem Slots.cascade_pair (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (a : Axis π) (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hb : Based alt d u) (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap)
    (redL : L.Reductive) (hι : IsLevi ι) (hp : RootPosition d ι dL e w) :
    JL.plus.map (ι.point (R := K)) = J.plus ⊓ (ι.point (R := K)).range ∧
    ∃ p : dL.CascadeParameters, Normalized π ι o (alongLevi e u) p ∧
      ι.point p.n = g ∧ project π (ι.tangent p.X) = blocks K alt o (indices n r) := by
  have hs := h.signs hg hw
  obtain ⟨p,hp',hm⟩ := h.cascade_matrix red hπ hl hr he h₂ hb hs redL hι hp
  exact ⟨levi_borel red redL hp,p,hp',hp'.product h h₂ a hg redL hp
    (h.cascade h₂ hb hs hr he redL hp) hr he,hm⟩

#print axioms Slots.levi
#print axioms levi_borel
#print axioms Normalized.product
#print axioms Slots.cascade_pair
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
