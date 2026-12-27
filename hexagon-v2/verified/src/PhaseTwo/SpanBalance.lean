import PhaseTwo.SpanPair

/-! # Flat weight arithmetic and component corrections -/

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


variable {B : Block d W}

theorem Block.mark_pos (hf : B.flat) (ha : B.long a) (hr : a ∈ d.roots) :
    Lattice.pair B.mark (signedCoroot d a) = 2 := by
  classical
  let i : B.nodes := ⟨a,B.node_iff.mpr ⟨hr,ha⟩⟩
  rw [Block.mark,sum_pair,Finset.sum_eq_single i]
  · exact pair_signedCoroot_self B.sign (B.signed ha.1)
  · intro j _ hj
    obtain ⟨hj',hl⟩ := B.node_iff.mp j.property
    have he := metric_pair_signed B.sign (B.signed ha.1) j.val
    have h₁ : j.val ≠ a := fun h => hj (Subtype.ext h)
    have h₂ : j.val ≠ -a := fun h => B.sign.asymmetric hr (h ▸ hj')
    rw [hf hl ha h₁ h₂,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos (B.signed ha.1)).ne'
  exact fun h => False.elim (h (Finset.mem_univ i))

theorem Block.mark_long (hf : B.flat) (ha : B.long a) :
    Lattice.pair B.mark (signedCoroot d a) = 2 ∨
      Lattice.pair B.mark (signedCoroot d a) = -2 := by
  rcases (d.mem_signedRoots _).mp (B.signed ha.1) with hr|hr
  · exact .inl (Block.mark_pos hf ha hr)
  have h := Block.mark_pos hf (B.long_neg ha) hr
  rw [signedCoroot_neg B.sign (B.signed ha.1),pair_neg] at h
  right
  omega

theorem Block.mark_short (hf : B.flat) (ha : B.short a) :
    4 ∣ Lattice.pair B.mark (signedCoroot d a) := by
  obtain ⟨b,hb,hc,_⟩ := Block.decompose ha
  rw [Block.short_coroot ha hb hc]
  have h := Block.mark_long hf hb
  have k := Block.mark_long hf hc
  omega

def Corrects (B : Block d W) (lam y : F.P) : Prop :=
  (∀ a ∈ d.roots, B.inside a → 4 ∣
    (2*Lattice.pair lam (d.coroot a) - Lattice.pair y (d.coroot a))) ∧
  (∀ a ∈ d.roots, ¬ B.inside a → Lattice.pair y (d.coroot a) = 0)

theorem Block.mark_corrects (h : Compatible d W lam) (hf : B.flat)
    (hz : ¬ Even (Lattice.pair lam (d.coroot B.z))) : Corrects B lam B.mark := by
  constructor
  · intro a hr hi
    rw [← signedCoroot_of_mem_roots d hr]
    by_cases he : Active F W a
    · have hh := Block.mark_short hf (a := a) ⟨hi,he⟩
      have hk := Block.even_short h (B := B) (a := a) ⟨hi,he⟩
      rw [even_iff_two_dvd] at hk
      omega
    have hh := Block.mark_long hf (a := a) ⟨hi,he⟩
    have hk := Block.odd_long h hf hz (a := a) ⟨hi,he⟩
    rw [even_iff_two_dvd] at hk
    omega
  intro a hr ho
  rw [← signedCoroot_of_mem_roots d hr,Block.mark,sum_pair]
  exact Finset.sum_eq_zero fun i _ =>
    Block.orthogonal_pair (B.node_iff.mp i.property).2.1 ((d.mem_signedRoots _).mpr (.inl hr)) ho

end
end PhaseTwo.Span
