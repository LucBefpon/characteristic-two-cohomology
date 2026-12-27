import PhaseTwo.ManuscriptBoundGeometryCancel

/-! # Corollary 10.3, deducing the geometric inputs in positive characteristic -/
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
variable [Algebra.FiniteType K A] [IsDomain A]
include E sm sep hc

/-- The square of a path of weight twice the negative root moves the
flag but contributes no linear term to a cancelling product. -/
theorem noDouble : d.NoDouble := by
  intro a ha hh
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  have h₁ := neg_ne_zero.mpr ((d.positive _).mp hh).1
  obtain ⟨v,hv,hp⟩ := d.signedRoot_exists ⟨_,negative_signed ha⟩
  obtain ⟨w,hw,hq⟩ := d.signedRoot_exists ⟨_,negative_signed hh⟩
  let p := weight_path d sm sep h₀ hp
  let q := weight_path d sm sep h₁ hq
  have he := q.moves h₁ hw ((support E sm sep).signed.asymmetric hh)
  have hq' : ∃ u : F.WeightPath (-a + -a) w, ¬ ∀ t, specializeAt t u.path ∈ F.plus := by
    rw [← neg_add]
    exact ⟨q,he⟩
  obtain ⟨u,hu⟩ := hq'
  have hn := (support E sm sep).signed.asymmetric ha
  obtain ⟨c,hc',hf⟩ := cancel E sm sep hc h₀ p.scaled u.square.scaled (p.moves h₀ hv hn)
    (u.square_moves hu)
  exact (p.combination u.square c).moves h₀ (by rw [add_zero];exact smul_ne_zero hc' hv) hn hf

end BeforeReduction

open PhaseTwo.ManuscriptPicard.Unipotent

/-- For the full unipotent variety, the ambient smooth connected group
and the self-centralizing torus suffice for the geometric hypotheses. -/
theorem geometry [IsAlgClosed K] [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : SmoothConnected G) (d : F.Data) (hc : F.T.SelfCentralizing) : Geometry d := by
  let := hs.domain p
  have sep := G.separating_of_reduced
  obtain ⟨_,_,_,_,_,_,E⟩ := extremeOrbit d hc
  exact ⟨⟨hc,BeforeReduction.support E hs.smooth sep⟩,hs.smooth,sep,
    BeforeReduction.noDouble E hs.smooth sep hc⟩

end
end PhaseTwo.ManuscriptBound
