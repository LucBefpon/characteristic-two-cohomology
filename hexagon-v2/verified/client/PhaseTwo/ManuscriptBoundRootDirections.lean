import PhaseTwo.ManuscriptBoundRootExtreme

/-! # Corollary 10.3, triangular paths through arbitrary Lie directions -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

open Point Polynomial Path Path.Scaled CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open scoped Pointwise

variable [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
  {π : Action K (G.Point K) V} {a i j : F.P} {x y : V} {v w : G.lie}
  {P Q : G.Point K[X]} (E : d.ExtremeOrbit π i x) (g : Geometry d)

include g in
theorem weight_path (ha : a ≠ 0) (hv : v ≠ 0) (hw : F.T.Weight a v) :
    Nonempty (F.WeightPath a v) := by
  obtain ⟨p,rfl⟩ := g.lift ((d.mem_signedRoots _).mpr (g.support a ha _ hv hw)) hw
  exact ⟨⟨p.path,p.scaled,fun _ => rfl⟩⟩

include E g

theorem positive_pair (ha : a ∈ d.roots) : 0 < F.normalPair i a := by
  obtain ⟨v,hv,hw⟩ := d.signedRoot_exists ⟨_,negative_signed ha⟩
  by_contra! he
  apply g.support.signed.asymmetric ha
  have hn := neg_ne_zero.mpr ((d.positive _).mp ha).1
  obtain ⟨p⟩ := weight_path g hn hv hw
  refine (d.positive _).mpr ⟨hn,v,p.inside (E.stabilizer p.path
    p.scaled.center (E.fixed_path p.scaled hn ?_)),hv,hw⟩
  rw [F.normalPair_symm,F.normalPair_neg,F.normalPair_symm a]
  omega

theorem admits (hw : F.T.Weight a v) (hv : v ≠ 0) : v ∈ paths d π x := by
  have h₁ : Along (descend d) 0 := Along.zero (F.attracting _).one_mem
  have h₂ : Along (F.T.τ.range : Set (G.Point K)) 0 := Along.zero F.T.τ.range.one_mem
  have h₃ : Along (stabilizes π x) 0 :=
    Along.zero (show π 1 x = x by rw [map_one,one_apply_eq_self])
  by_cases ha : a = 0
  · subst a
    exact ⟨0,v,0,h₁,⟨_,F.T.line_velocity (g.central _ hw),fun _ => ⟨_,rfl⟩⟩,h₃,by simp⟩
  obtain ⟨p⟩ := weight_path g ha hv hw
  rcases g.support a ha v hv hw with hp|hm
  · exact ⟨0,0,v,h₁,h₂,p.along (E.fixed_path p.scaled ha (positive_pair E g hp).le),by simp⟩
  have hh := (g.support).positive _ hm
  have he : 0 < Lattice.pair a (-d.twiceRho) := by
    simpa only [height,Lattice.pair,Pi.neg_apply,mul_neg,neg_mul] using hh
  exact ⟨v,0,0,p.along (p.scaled.contracted he),h₂,h₃,by simp⟩

theorem directions [Algebra.FiniteType K A] : G.AllDirections (triangular d π x) := by
  intro v
  obtain ⟨S,u,hu,he⟩ := ad_expansion F.T v
  have hm : v ∈ paths d π x := by
    rw [← he]
    exact (paths d π x).sum_mem (fun j hj => admits E g (hu j hj).1 (hu j hj).2)
  obtain ⟨b,c,e,hb,hc,hpath,rfl⟩ := hm
  exact (hb.mul hc).mul hpath

end
end PhaseTwo.ManuscriptBound
