import PhaseTwo.ManuscriptBoundGeometrySupport

/-! # Corollary 10.3, the extreme line through lifted paths -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

namespace BeforeReduction

open Point Polynomial Path Path.Scaled CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open scoped Pointwise

variable [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
  {π : Action K (G.Point K) V} {a i j : F.P} {x y : V} {v w : G.lie}
  {P Q : G.Point K[X]} (E : d.ExtremeOrbit π i x) (sm : G.Smooth) (sep : G.separating) (hc : F.T.SelfCentralizing)
include E sm sep hc

theorem admits (hw : F.T.Weight a v) (hv : v ≠ 0) : v ∈ paths d π x := by
  have h₁ : Along (descend d) 0 := Along.zero (F.attracting _).one_mem
  have h₂ : Along (F.T.τ.range : Set (G.Point K)) 0 := Along.zero F.T.τ.range.one_mem
  have h₃ : Along (stabilizes π x) 0 :=
    Along.zero (show π 1 x = x by rw [map_one,one_apply_eq_self])
  by_cases ha : a = 0
  · subst a
    exact ⟨0,v,0,h₁,⟨_,F.T.line_velocity (hc _ hw),fun _ => ⟨_,rfl⟩⟩,h₃,by simp⟩
  let p := weight_path d sm sep ha hw
  rcases support E sm sep a ha v hv hw with hp|hm
  · exact ⟨0,0,v,h₁,h₂,p.along (E.fixed_path p.scaled ha (positive_pair E sm sep hp).le),by simp⟩
  have hh := (support E sm sep).positive _ hm
  have he : 0 < Lattice.pair a (-d.twiceRho) := by
    simpa only [height,Lattice.pair,Pi.neg_apply,mul_neg,neg_mul] using hh
  exact ⟨v,0,0,p.along (p.scaled.contracted he),h₂,h₃,by simp⟩

theorem directions [Algebra.FiniteType K A] : G.AllDirections (triangular d π x) := by
  intro v
  obtain ⟨S,u,hu,he⟩ := ad_expansion F.T v
  have hm : v ∈ paths d π x := by
    rw [← he]
    exact (paths d π x).sum_mem (fun j hj => admits E sm sep hc (hu j hj).1 (hu j hj).2)
  obtain ⟨b,c,e,hb,hc,hpath,rfl⟩ := hm
  exact (hb.mul hc).mul hpath

end BeforeReduction

end
end PhaseTwo.ManuscriptBound
