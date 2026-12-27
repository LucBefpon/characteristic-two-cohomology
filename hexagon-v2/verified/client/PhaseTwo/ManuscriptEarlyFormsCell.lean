import PhaseTwo.ManuscriptEarlyFormsUpper
import PhaseTwo.ManuscriptEarlyFormsRootAd
import CharTwo.LocalLongest

/-! # Density of the longest double cell in the characteristic zero group -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)

variable [Infinite L] [Algebra.FiniteType L B]
   (geom : Geometry E) (o : d.Opposes) (w : d.InvolutiveLongest) (h : d.Expansion)
include geom o w h

omit [Algebra.FiniteType L B] in
theorem admits {j : D.P} (hj : j ∈ E.signedRoots) (v : H.lie) (hv : D.T.Weight j v) :
    v ∈ directions E (e.longest P) := by
  rcases (E.mem_signedRoots _).mp hj with hp|hm
  · obtain ⟨p,rfl⟩ := geom.lift hj hv
    refine ⟨Parameter.vector p,0,0,?_,Along.zero D.T.τ.range.one_mem,
      Along.zero (opposite E _).one_mem,by simp⟩
    simpa only [one_smul] using (show Along (upper E) ((1:L) • Parameter.vector p) from
      ⟨_,Parameter.velocity p 1,fun _ => upper_parameter E hp p _⟩)
  obtain ⟨i,hi,he⟩ := e.flips o w hm
  let g := e.longest P
  have hw : Function.Involutive (e.transport d.w₀.toLinearMap) := by
    intro x
    obtain ⟨y,rfl⟩ := e.wt.surjective x
    rw [e.transport_apply,e.transport_apply]
    exact congrArg e.wt (w y)
  have hu := ((e.implements P h).inv_of_involution hw).adjoint hv
  rw [← he,hw i] at hu
  obtain ⟨p,hp⟩ := geom.lift (geom.positive hi) hu
  refine ⟨0,0,localAd g ((1:L) • Parameter.vector p),Along.zero (upper E).one_mem,
    Along.zero D.T.τ.range.one_mem,?_,?_⟩
  · exact ⟨_,(Parameter.velocity p 1).conj g, fun _ => opposite_mem g (upper_parameter E hi p _)⟩
  rw [zero_add,zero_add,one_smul,hp,← localAd_mul,show g * (e.longest P)⁻¹ = 1 from
    mul_inv_cancel _,localAd_one]

theorem all (v : H.lie) : v ∈ directions E (e.longest P) := by
  obtain ⟨S,u,hu,rfl⟩ := ad_expansion D.T v
  refine AddSubmonoid.sum_mem _ fun i hi => ?_
  obtain ⟨hw,hn⟩ := hu i hi
  by_cases h0 : i = 0
  · subst i
    exact ⟨0,u 0,0,Along.zero (upper E).one_mem,
      ⟨_,D.T.line_velocity (geom.central _ hw),fun _ => ⟨_,rfl⟩⟩,
      Along.zero (opposite E _).one_mem,by simp⟩
  exact e.admits P geom o w h ((E.mem_signedRoots _).mpr (geom.support i h0 _ hn hw)) _ hw

theorem cell [IsDomain B] (z : B)
    (hz : ∀ u ∈ upper E, ∀ t, ∀ v ∈ upper E,
      (u * D.T.τ t * e.longest P * v).eval z = 0) : z = 0 := by
  let g := e.longest P
  let S := {a | ∃ u ∈ upper E, ∃ t, ∃ v ∈ opposite E g, u * D.T.τ t * v = a}
  have hs (x : H.lie) : ∃ f : L → H.Point L, HasVelocity f x ∧ ∀ t, f t ∈ S := by
    obtain ⟨x,y,z,⟨_,hx,hf⟩,⟨_,hy,ht⟩,⟨_,hz,hk⟩,rfl⟩ := e.all P geom o w h x
    refine ⟨_,(hx.mul hy).mul hz,fun t => ?_⟩
    obtain ⟨u,hu⟩ := ht t
    exact ⟨_,hf t,u,_,hk t,by rw [hu]⟩
  have h0 : H.regularR g z = 0 := by
    apply dense hs
    rintro _ ⟨u,hu,t,_,⟨v,hv,rfl⟩,rfl⟩
    rw [← H.regular_apply,H.regular_right]
    change (u * D.T.τ t * (g*v*g⁻¹) * g).eval z = 0
    rw [mul_assoc,inv_mul_cancel_right,← mul_assoc]
    exact hz _ hu _ _ hv
  have hh := congrArg (H.regularR g⁻¹) h0
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh

end Match

end
end PhaseTwo.Manuscript.Forms
