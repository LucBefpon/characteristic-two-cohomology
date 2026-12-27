import PhaseTwo.ManuscriptTableSpRow
import PhaseTwo.ManuscriptTableSpFaces
import PhaseTwo.ManuscriptTableSpReflections
import PhaseTwo.ManuscriptTableSpOmega

/-! # §9, the three Sp₄ rows including both orbit maps and their surviving faces -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

namespace Sp

/-- A table entry gives the exact Weyl label, all four numerical
quantities, the complete generating set, and the two geometric rows. -/
structure Entry (red : G.Reductive) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (J : Finset F.P) (p r a o m k : ℕ) (S : Set F.P) : Prop where
  label : ∃ hj : OppositionStable d J, w = wOppFace (d.index_geometry red).1 hj
  fixes : ∀ i ∈ J, w i = i
  pairs : p_w d w = p
  minus : r_w w = r
  differential : a_w w = a
  obstruction : (Omega d w).card = o
  generators : face d J = AddSubmonoid.closure S
  geometry : Row.{v} red d w J m k

namespace Based
variable (B : Based d) (red : G.Reductive)

include B in
theorem entry {J : Finset F.P} {p r a m k : ℕ} {S : Set F.P}
    (hj : OppositionStable d J) (he : wOppFace (d.index_geometry red).1 hj = w)
    (hf : ∀ i ∈ J, wOppFace (d.index_geometry red).1 hj i = i)
    (hp : p_w d (wOppFace (d.index_geometry red).1 hj) = p)
    (hr : r_w (wOppFace (d.index_geometry red).1 hj) = r)
    (ha : a_w w = a) (hm : p+r = m) (hk : p+a = k)
    (hs : face d J = AddSubmonoid.closure S) :
    Entry.{v} red d w J p r a 0 m k S := by
  subst w
  let h := (d.index_geometry red).1
  obtain ⟨_,_,e,⟨t⟩⟩ := reductive_root_hypotheses d red
  have hΩ := B.omega_empty (wOppFace_weylInvolution h (h.opposes e) e t hj)
  refine ⟨⟨hj,rfl⟩,hf,hp,hr,ha,by rw [hΩ,Finset.card_empty],hs,
    row red h hj hf ?_ ?_ ?_⟩
  · rw [OmegaPos,hΩ,Finset.empty_inter,Finset.sdiff_empty]
  · rw [hΩ,Finset.card_empty,Nat.add_zero,hp,hr,hm]
  rw [hp,ha,hk]

theorem long_row : Entry.{v} red d B.long {B.β} 3 1 0 0 4 3 {B.ω₁} := by
  let h := (d.index_geometry red).1
  obtain ⟨hj,hw,hf,hp,hr⟩ := single red h (B.longest red) (B.r_eq red) B.simple_β
  rw [B.N_eq] at hp
  exact B.entry red hj (LinearEquiv.ext fun i => (hw i).trans (B.long_action h i).symm)
    hf hp hr (rank_zero (B.long_action h) B.β_double) rfl rfl (B.long_generators h (B.longest red))

theorem short_row : Entry.{v} red d B.short {B.α} 3 1 1 0 4 4 {B.ω₂} := by
  let h := (d.index_geometry red).1
  obtain ⟨hj,hw,hf,hp,hr⟩ := single red h (B.longest red) (B.r_eq red) B.simple_α
  rw [B.N_eq] at hp
  exact B.entry red hj (LinearEquiv.ext fun i => (hw i).trans (B.short_action h i).symm)
    hf hp hr (rank_one (B.short_action h) ⟨_,(B.fundamental h).1⟩ B.α_odd) rfl rfl
    (B.short_generators h (B.longest red))

theorem longest_row : Entry.{v} red d d.w₀ ∅ 4 2 0 0 6 4 {B.ω₁,B.ω₂} := by
  let h := (d.index_geometry red).1
  obtain ⟨hj,hw,hp,hr⟩ := empty red h (B.longest red) (B.r_eq red)
  rw [B.N_eq] at hp
  exact B.entry red hj hw (by simp) hp hr (rank_neg (B.longest red)) rfl rfl
    (B.full_generators h (B.longest red))

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
