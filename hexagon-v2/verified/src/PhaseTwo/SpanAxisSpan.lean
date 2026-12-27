import PhaseTwo.SpanAxes

/-! # Every long root meets a maximal short orthogonal system -/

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


variable {B : Block d W} (S : Axes B)

theorem Axes.long_touches (hn : ¬ B.flat) (hb : B.long b) :
    ∃ a ∈ S.basis, d.metric a b ≠ 0 := by
  obtain ⟨a,ha⟩ := S.exists
  obtain ⟨u,hu,h⟩ := B.touches_long (S.short ha)
  rw [d.metric_symm] at h
  apply B.long_step (P := fun b => ∃ a ∈ S.basis, d.metric a b ≠ 0) hn hu hb ⟨a,ha,h⟩
  rintro x y hx _ ⟨i,hi,he⟩ hxy
  by_cases hz : d.metric i y = 0
  · obtain ⟨c,hc,heq⟩ := S.permute hi hx
    have hk : d.metric (signedReflection d x i) y ≠ 0 := by
      have h₀ := B.signed_touch (S.short hi) hx he
      rw [signedReflection_apply,d.metric_sub,d.metric_smul,hz,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (by omega) hxy)
    refine ⟨_,hc,?_⟩
    rcases heq with h'|h'
    · rwa [h'] at hk
    rwa [h',d.metric_neg,neg_ne_zero] at hk
  exact ⟨i,hi,hz⟩

theorem Axes.orthogonal_long (hn : ¬ B.flat) (h : ∀ i ∈ S.basis, d.metric lam i = 0)
    (hb : B.long b) : d.metric lam b = 0 := by
  obtain ⟨a,ha,he⟩ := S.long_touches hn hb
  obtain ⟨c,hc,heq⟩ := S.permute ha hb
  have hz : d.metric lam (signedReflection d b a) = 0 := by
    rcases heq with h'|h'
    · rw [h',h _ hc]
    rw [h',metric_neg_right,h _ hc,neg_zero]
  rw [signedReflection_apply,metric_sub_right,metric_smul_right,h _ ha,zero_sub,neg_eq_zero] at hz
  have hh := B.signed_touch (S.short ha) hb he
  exact (mul_eq_zero.mp hz).resolve_left (by omega)

theorem Axes.orthogonal (hn : ¬ B.flat) (h : ∀ i ∈ S.basis, d.metric lam i = 0)
    (ha : B.inside a) : d.metric lam a = 0 := by
  by_cases hh : Active F W a
  · obtain ⟨b,hb,hc,_⟩ := Block.decompose (B := B) (a := a) ⟨ha,hh⟩
    have he := S.orthogonal_long hn h hc
    rw [metric_sub_right,metric_smul_right,S.orthogonal_long hn h hb] at he
    omega
  exact S.orthogonal_long hn h ⟨ha,hh⟩

def Axes.coeff (lam a : F.P) : ℤ := Lattice.pair lam (signedCoroot d a) / 2

def Axes.projection (lam : F.P) := ∑ i ∈ S.basis, Axes.coeff (d := d) lam i • i

theorem Axes.project_axis (h : Compatible d W lam) (ha : a ∈ S.basis) :
    Lattice.pair (S.projection lam) (signedCoroot d a) = Lattice.pair lam (signedCoroot d a) := by
  rw [Axes.projection,sum_pair,Finset.sum_eq_single_of_mem a ha]
  · have he := Block.even_short h (S.short ha)
    rw [smul_pair,pair_signedCoroot_self B.sign (B.signed (S.short ha).1),Axes.coeff]
    rw [even_iff_two_dvd] at he
    omega
  intro b hb hne
  rw [smul_pair,S.pair_zero hb ha hne,mul_zero]

theorem Axes.project (hn : ¬ B.flat) (h : Compatible d W lam) (ha : B.inside a) :
    Lattice.pair (S.projection lam) (signedCoroot d a) = Lattice.pair lam (signedCoroot d a) := by
  have he : ∀ i ∈ S.basis, d.metric (S.projection lam - lam) i = 0 := by
    intro i hi
    have hh := metric_pair_signed B.sign (B.signed (S.short hi).1) (S.projection lam - lam)
    rw [sub_pair,S.project_axis h hi,sub_self,zero_mul] at hh
    omega
  apply sub_eq_zero.mp
  rw [← sub_pair]
  have hr := B.signed ha
  have hh := metric_pair_signed B.sign hr (S.projection lam - lam)
  rw [S.orthogonal hn he ha,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (signedRoot_metric_pos hr).ne'

end
end PhaseTwo.Span
