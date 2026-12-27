import PhaseTwo.ManuscriptPicardBruhatDescent

/-!
# Simple reflection representatives and the upper half generate the group
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

open CharTwo.Symbol
variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem generate (g : Geometry d) (H : Subgroup (G.Point K)) (ht : F.T.τ.range ≤ H)
    (hr : ∀ a ∈ d.signedRoots, ∀ q : F.Parameter a, ∀ t, q.u t ∈ H) (x : G.Point K) :
    x ∈ H := by
  have hw (v : G.lie) : v ∈ velocities H := by
    obtain ⟨S,w,hw,rfl⟩ := ad_expansion F.T v
    refine (velocities H).sum_mem fun i hi => ?_
    obtain ⟨hv,hn⟩ := hw i hi
    by_cases h0 : i = 0
    · subst i
      exact F.T.velocity ht (g.central _ hv)
    have hs := (d.mem_signedRoots _).mpr (g.support i h0 _ hn hv)
    obtain ⟨q,hq⟩ := g.lift hs hv
    simpa only [one_smul,hq] using Parameter.in_group q (hr i hs q) 1
  obtain ⟨_,hy,z,hz,rfl⟩ := translate (subgroup H) hw x
  exact (H.mul_mem_cancel_right hz).mp hy

theorem simple_generate (g : Geometry d) (P : Pins d) (H : Subgroup (G.Point K))
    (hu : F.T.half d.twiceRho ≤ H)
    (hn : ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → (P a ha).n ∈ H)
    (x : G.Point K) : x ∈ H := by
  have hs := (F.T.rising_half _).trans hu
  refine generate g H ((F.T.torus_half _).trans hu) ?_ x
  intro a ha q t
  rcases (d.mem_signedRoots _).mp ha with hp|hp
  · exact hs (root_mem q (g.support.positive _ hp) t)
  generalize h : -a = b at hp
  have e : a = -b := by rw [←h,neg_neg]
  subst a
  exact descend g P H hs hn hp q t

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
