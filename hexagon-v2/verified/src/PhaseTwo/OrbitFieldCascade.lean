import PhaseTwo.RepCascadeImage
import PhaseTwo.RootField

/-! # Root parameters and the conjugacy calculation for an embedded cascade -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open Rep HeightConjugate
variable {L A B : Type} [Field L] [CharP L 2] [IsAlgClosed L]
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    {G : AffineGroup L A} {H : AffineGroup L B} {F : G.Flag} {P : H.Flag}
    {d : F.Data} {b : P.Data} {e : P.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}
    {ι : H.Hom G}
open Polynomial

omit [CharP L 2] in
theorem push_arc (ι : H.Hom G) (c : H.Arc L) :
    ∃ v : G.Arc L, v.tangent = ι.tangent c.tangent ∧
      ∀ s, v.specialize s = ι.point (c.specialize s) := by
  let p : G.Point L[X] := ι.point (⟨c.family⟩ : H.Point L[X])
  have he (s : L) : Point.specializeAt s p = ι.point (c.specialize s) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.specializeAt_eval,Hom.point_eval,Hom.point_eval,Arc.specialize_eval]
  have h₀ : Point.specializeAt 0 p = 1 := by rw [he,c.specialize_zero,map_one]
  have h₁ (s : L) : (Point.specializeAt s p)⁻¹ = Point.specializeAt s p := by
    rw [he,← map_inv,c.specialize_inv]
  refine ⟨p.toArc h₀ h₁,?_,he⟩
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Arc.tangent_apply,Hom.tangent_apply,Arc.tangent_apply]
  rfl

omit [CharP L 2] [IsAlgClosed L] in
theorem parameter_scale (h : Matches ι e) {a : P.P} (p : P.Parameter a)
    (t : TorusPoints L F.rank) (s : L) :
    F.T.τ t * ι.point (p.u s) * (F.T.τ t)⁻¹ = ι.point (p.u ((character (e a) t : L) * s)) := by
  obtain ⟨u,rfl⟩ := Matches.onto e t
  rw [← h,← map_inv,← map_mul,← map_mul,p.scales,character_pull,LinearEquiv.coe_coe,
    e.symm_apply_apply]

omit [CharP L 2] in
theorem cascade_scale (b : P.Data) (c : ↥b.cascade → Lˣ) :
    ∃ t : TorusPoints L P.rank, ∀ i : b.cascade, character (-i.val) t = c i := by
  let u (a : P.P) := if h : a ∈ b.cascade then c ⟨a,h⟩ else 1
  obtain ⟨t,ht⟩ := b.recursion.torus_onto (fun i hi => (b.reflection i hi).1)
    (fun i => (u i)⁻¹)
  refine ⟨t,fun i => ?_⟩
  rw [character_neg,ht i.val i.property,inv_inv]
  simp only [u,dite_eq_left i.property]

theorem cascade_vector (r : b.CascadeParameters) (c : ↥b.cascade → Lˣ) :
    ∃ t : H.Point L, localAd t r.X = ∑ i, (c i : L) • r.E i := by
  obtain ⟨t,ht⟩ := cascade_scale b c
  refine ⟨P.T.τ t,?_⟩
  rw [CascadeParameters.X,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [CascadeParameters.E,(r.root i).minus.vector_weight,ht]

variable [Algebra.FiniteType L B]

theorem cascade_point (red : H.Reductive) (r : b.CascadeParameters) (c : ↥b.cascade → Lˣ) :
    IsConj r.n (b.order.map fun i => (r.root i).minus.u (c i : L)).prod := by
  obtain ⟨p,hs,he⟩ := r.extend red
  have h := hs.support.strong p
  obtain ⟨hn,hl,_⟩ := r.realizes he
  have hu : IsConj r.n (r.lower 1) := by
    refine isConj_iff.mpr ⟨p.upperProduct 1,?_⟩
    rw [← hn,← hl,h.upper_inv,h.gauss]
  apply hu.trans
  obtain ⟨t,ht⟩ := cascade_scale b c
  refine isConj_iff.mpr ⟨P.T.τ t,?_⟩
  change MulAut.conj (P.T.τ t) (r.lower 1) = _
  rw [CascadeParameters.lower,map_list_prod,List.map_map]
  simp only [Function.comp_def,MulAut.conj_apply,Parameter.scales,ht,mul_one]

end
end PhaseTwo.OrbitField
