import PhaseTwo.SpanInvolution
import PhaseTwo.ResidualAnti
import PhaseTwo.RepOpenLabel

/-! # Principal minors on a Borel orbit through a normalizer -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} {v : G.lie}


variable {f : A} {u : G.Point K}

theorem conjugated_minor (red : G.Reductive) (hd : d.Dominant lam) (hf : F.Minor lam f)
    (hn : F.Implements n w.toLinearMap) (hu : u ∈ F.U) :
    (n⁻¹ * u * n).eval f = 1 := by
  have hu' : u ∈ F.T.rising d.twiceRho := by
    rw [← SetLike.mem_coe,← (d.radicals red).1]
    exact hu
  obtain ⟨p,hp,h⟩ := (show F.T.Collapses d.twiceRho u from hu') (G.diagonal n f)
  have he (z : Kˣ) : p.eval z.val = (n⁻¹ * u * n).eval f := by
    rw [h,G.diagonal_apply,← Hom.point_eval,conjugate_at,F.T.flow_eq]
    obtain ⟨t,ht,_⟩ := hn (cocharacter d.twiceRho z)
    rw [show n⁻¹*(F.T.τ (cocharacter d.twiceRho z)*u*(F.T.τ (cocharacter d.twiceRho z))⁻¹)*n =
      (n⁻¹*F.T.τ (cocharacter d.twiceRho z)*n)*(n⁻¹*u*n)*
        (n⁻¹*F.T.τ (cocharacter d.twiceRho z)*n)⁻¹ by group,ht,minor_conj red hd hf]
  have heq : p = C ((n⁻¹ * u * n).eval f) := by
    apply poly_units_ext
    intro z
    rw [he,eval_C]
  rw [heq,eval_C,G.diagonal_apply,Hom.counit,hf.norm] at hp
  exact hp

theorem commutator_minor (red : G.Reductive) (hd : d.Dominant lam) (hf : F.Minor lam f)
    (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) (hu : u ∈ F.U)
    (t : TorusPoints K F.rank) :
    (F.T.τ t*u*n*(F.T.τ t*u)⁻¹*n⁻¹).eval f =
      (character (w lam - lam) t : K) := by
  have he : F.T.τ t*u*n*(F.T.τ t*u)⁻¹*n⁻¹ =
      F.T.τ t*(u*(n⁻¹*u⁻¹*n))*(n⁻¹*(F.T.τ t)⁻¹*n) := by
    calc
      _ = F.T.τ t*(u*(n*u⁻¹*n⁻¹))*(n*(F.T.τ t)⁻¹*n⁻¹) := by group
      _ = _ := by rw [hi]
  obtain ⟨s,hs',hc⟩ := hn t⁻¹
  rw [he,← map_inv,hs',minor_torus hf,minor_torus_left red hd hf,minor_upper hf hu,
    conjugated_minor red hd hf hn (unipotents_inv hu),mul_one,← hc,LinearEquiv.coe_coe,map_neg,
    character_inv,character_neg,inv_inv,sub_eq_add_neg,character_add,Units.val_mul]

theorem dominant_difference (red : G.Reductive) (d : F.Data) (a : F.P) :
    ∃ y, d.Dominant (a+y) ∧ d.Dominant y := by
  let y := ∑ b ∈ d.roots, b
  let n : ℤ := ∑ b ∈ d.roots, |Lattice.pair a (d.coroot b)|
  have hy (b : F.P) (hb : b ∈ d.roots) : 1 ≤ Lattice.pair y (d.coroot b) := by
    rw [show y = _ from rfl,sum_pair]
    have := (d.parity red).signed.strictly_dominant hb
    omega
  have h₃ (b) (hb : b ∈ d.roots) : |Lattice.pair a (d.coroot b)| ≤ n :=
    Finset.single_le_sum (fun i _ => abs_nonneg (Lattice.pair a (d.coroot i))) hb
  refine ⟨n • y,fun b hb => ?_,fun b hb => ?_⟩
  · rw [add_pair,smul_pair]
    have h₄ := mul_le_mul_of_nonneg_left (hy b hb) ((abs_nonneg _).trans (h₃ b hb))
    rw [mul_one] at h₄
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans ((h₃ b hb).trans h₄))
  rw [smul_pair]
  exact mul_nonneg ((abs_nonneg _).trans (h₃ b hb)) (by have := hy b hb;omega)

end
end PhaseTwo.Toral
