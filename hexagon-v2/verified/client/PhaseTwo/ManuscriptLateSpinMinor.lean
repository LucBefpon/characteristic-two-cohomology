import PhaseTwo.ManuscriptLateSpinMap

/-! # Corollaries 12.4 and 12.5, the spin minor detects the missing infinitesimal coordinate -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open SO (Index Tail)
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open CharTwo.Highest CharTwo.Extension.FaceData

theorem dominant : d.Dominant M.c.character := by
  apply (M.rank.support.positive.dominant_simple _).mpr
  intro a ha
  have h := M.c.character_eval ⟨a,ha⟩
  change 0 ≤ Lattice.pair M.c.character (d.coroot (⟨a,ha⟩ : Node d).val)
  rw [h]
  split <;> decide

def minor := principalMinor M.red F d _ M.dominant

theorem minor_spec : F.Minor M.c.character M.minor :=
  principalMinor_spec M.red F d _ M.dominant

theorem minor_torus (u : TorusPoints K F.rank) :
    (F.T.τ u).eval M.minor = (character (-M.c.character) u : K) := by
  simpa only [one_mul,mul_one] using
    M.minor_spec.at_product (unipotents_one F.plus) u (unipotents_one F.minus)

theorem minor_fixed (u : TorusPoints K F.rank) :
    (AffineGroup.conjugate (F.T.τ u)⁻¹).pull M.minor = M.minor := by
  apply M.sep
  intro g
  rw [localAd_pull,mul_assoc,minor_torus_left M.red M.dominant M.minor_spec,← map_inv]
  have hh : (g * F.T.τ u⁻¹).eval M.minor =
      (character (-M.c.character) u⁻¹ : K) * g.eval M.minor := by
    rw [← G.regular_apply,← G.regular_right,M.minor_spec.torus,map_smul,Pi.smul_apply]
    rfl
  rw [hh,character_inv,← mul_assoc,Units.mul_inv,one_mul]

theorem minor_deriv : G.jetCovector M.minor = M.t := by
  ext x
  refine on_weights d (fun z => G.jetCovector M.minor z = M.t z) ?_ ?_ x
  · intro u v hu hv
    rw [map_add,map_add,hu,hv]
  intro α y hy
  by_cases ha : α = 0
  · subst α
    have ht := M.rank.central _ hy
    rw [M.t_toral ht,jetCovector_apply,← F.T.dChar_eq ht _ (M.minor_torus),
      F.T.dChar_neg ht,CharTwo.neg_eq]
  rw [M.t_zero hy ha]
  by_contra hn
  exact ha (jet_weight hy hn (β := 0) (fun t => by
    rw [M.minor_fixed,character_zero,Units.val_one,one_smul]))

theorem conjugate_minor (u : TorusPoints K F.rank) (z : G.Point R) :
    ((AffineGroup.base R (F.T.τ u))*z*(AffineGroup.base R (F.T.τ u))⁻¹).eval M.minor =
      z.eval M.minor := by
  have h := congrArg z.eval (M.minor_fixed u)
  rwa [← Hom.point_eval,AffineGroup.conjugate_point,base_inv,inv_inv] at h

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
