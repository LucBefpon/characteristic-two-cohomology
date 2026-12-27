import PhaseTwo.SpanCocycle

/-! # The character test from a fourth-order correction -/

namespace PhaseTwo.Span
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


variable {red : G.Reductive} (P : Packet red d x) {v : G.lie}

theorem dominant_fourth (red : G.Reductive) (d : F.Data) (lam : F.P) :
    ∃ y, d.Dominant (lam+((y+y)+(y+y))) := by
  let n := ∑ a ∈ d.roots, (Lattice.pair lam (d.coroot a)).natAbs
  refine ⟨n • d.rootSum,fun a ha => ?_⟩
  have hi : (Lattice.pair lam (d.coroot a)).natAbs ≤ n :=
    Finset.single_le_sum (f := fun b => (Lattice.pair lam (d.coroot b)).natAbs)
      (fun _ _ => Nat.zero_le _) ha
  have hp : 0 < Lattice.pair d.rootSum (d.coroot a) := by
    rw [Data.rootSum,sum_pair]
    exact (d.parity red).signed.strictly_dominant ha
  have hl : (n : ℤ) ≤ (n : ℤ) * Lattice.pair d.rootSum (d.coroot a) :=
    le_mul_of_one_le_right (by omega) (by omega)
  rw [add_pair,add_pair,add_pair,← natCast_zsmul,smul_pair]
  omega

include P in
theorem AtVertex.corrected (hv : AtVertex red x v F)
    (h : Recorded d (expPoint red x).val v b) (he : Fourth d (orbitSpan x.val) (lam+lam-b)) :
    F.T.dChar lam v = 0 := by
  obtain ⟨y,hy⟩ := dominant_fourth red d (lam+lam-b)
  let μ := lam+lam-b+((y+y)+(y+y))
  have hμ : Fourth d (orbitSpan x.val) μ := by
    intro i hi hs
    have hh := he i hi hs
    unfold μ
    rw [add_pair,add_pair,add_pair]
    omega
  have hm : EvenWeight d μ := by
    intro i
    have hh := h.1 i.val (node_root i)
    rw [even_iff_two_dvd] at hh ⊢
    unfold μ
    rw [add_pair,sub_pair,add_pair,add_pair,add_pair]
    omega
  have hz : F.T.dChar μ v = 0 := by
    unfold μ
    simp only [sub_eq_add_neg,F.T.dChar_add hv.toral,F.T.dChar_neg hv.toral,h.2.1,
      twice K,neg_zero]
  let f := principalMinor red F d μ hy
  have hf : F.Minor μ f := principalMinor_spec red F d μ hy
  obtain ⟨_,hb,g,hg,hg',hgr⟩ := h
  let θ := -lam+b+(-(y+y))
  have hθ : LogWeight d (θ+θ) (f*g) := by
    have he : θ+θ = -μ+b := by unfold θ μ; abel
    rw [he]
    exact (hm.log red hy hf).mul hg
  obtain ⟨z,heq⟩ := hθ.square red (fun u hu => by rw [F.T.dChar_add hu,twice K])
  have hr := ((P.rooted hμ hy hf hv hz).mul hgr).jet hv.tangent heq
  rw [square_torus hθ.torus (by rw [map_mul,hf.norm,hg',one_mul]) heq hv.toral] at hr
  unfold θ at hr
  rwa [F.T.dChar_add hv.toral,F.T.dChar_add hv.toral,F.T.dChar_neg hv.toral,
    F.T.dChar_neg hv.toral,F.T.dChar_add hv.toral,twice K,neg_zero,hb,add_zero,add_zero,
    neg_eq_zero] at hr

end
end PhaseTwo.Span
