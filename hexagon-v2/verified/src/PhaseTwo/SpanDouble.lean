import PhaseTwo.SpanMissing
import AstraSprint.ZeroRoots
import PhaseTwo.ACExtreme

/-! # Only a missing double edge can obstruct the vertex bound -/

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


variable {c z : F.P}

structure Mixed (d : F.Data) (W : Submodule K G.lie) (z : F.P) : Prop where
  root : z ∈ d.roots
  missing : ¬ Active F W z
  support : Supported d W z

theorem mixed_bound (red : G.Reductive) (d : F.Data) (x : Null G)
    (h : ∀ z, ¬ Mixed d (orbitSpan x.val) z) : Bound red x := by
  apply support_bound red d x (orbit_stable x.val)
  intro b hb h'
  exact by_contra fun hn => h b ⟨hb,hn,h'⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem double_pair (hs : d.Signed) (hd : d.NoDouble)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (hn : a ≠ b)
    (he : Even (Lattice.pair b (d.coroot a))) (hnz : Lattice.pair a (d.coroot b) ≠ 0) :
    (Lattice.pair a (d.coroot b) = 1 ∧ Lattice.pair b (d.coroot a) = 2) ∨
    (Lattice.pair a (d.coroot b) = -1 ∧ Lattice.pair b (d.coroot a) = -2) := by
  have has := (d.mem_signedRoots a).mpr (.inl ha)
  have hbs := (d.mem_signedRoots b).mpr (.inl hb)
  have hne : a ≠ -b := fun h => hs.asymmetric hb (h ▸ ha)
  have h := pair_mul_pair_bounds hs hd has hbs hn hne
  have k := abs_pair_le_three hs hd hbs has
  rw [signedCoroot_of_mem_roots d ha,signedCoroot_of_mem_roots d hb] at h
  rw [signedCoroot_of_mem_roots d ha] at k
  have hz := mt (d.pair_zero_iff ha hb).mpr hnz
  obtain ⟨u,hu⟩ := he
  rcases (by omega : Lattice.pair b (d.coroot a) = 2 ∨ Lattice.pair b (d.coroot a) = -2)
    with h₂|h₂ <;> rw [h₂] at h <;> omega

theorem double_metric (red : G.Reductive) (hs : Stable G W)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (h : Active F W a) (hm : ¬ Active F W b)
    (he : Lattice.pair a (d.coroot b) ≠ 0) :
    d.metric b b = 2 * d.metric a a := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hn : a ≠ b := fun he => hm (he ▸ h)
  have hm₁ := d.metric_pair ha b
  have hm₂ := d.metric_pair hb a
  rw [d.metric_symm b a] at hm₁
  rcases double_pair rank.support.signed hd ha hb hn (missing_even red hs ha hb h hm) he
    with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁] at hm₂ <;> rw [h₂] at hm₁ <;> omega

theorem vertex_of_no_double_edge (red : G.Reductive) (d : F.Data) (x : Null G)
    (h : ∀ a ∈ d.roots, ∀ b ∈ d.roots, Lattice.pair a (d.coroot b) ≠ 0 →
      d.metric b b ≠ 2 * d.metric a a) : Vertex red x := by
  apply vertex_of_bound red x (mixed_bound red d x ?_)
  rintro b ⟨hb,hm,a,ha,hx,he⟩
  exact h a ha b hb he (double_metric red (orbit_stable x.val) ha hb hx hm he)

theorem vertex_simply_laced (red : G.Reductive) (d : F.Data) (x : Null G)
    (sl : CharTwo.AstraSprint.ZeroRoots.SimplyLaced d) : Vertex red x := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  apply vertex_of_bound red x (mixed_bound red d x ?_)
  rintro b ⟨hb,hm,a,ha,hx,he⟩
  have hn : a ≠ b := fun h => hm (h ▸ hx)
  have hev := missing_even red (orbit_stable x.val) ha hb hx hm
  have hr := rank.support.signed b hb a ha
  have hs : d.rootReflection b a ∈ d.signedRoots := (d.mem_signedRoots _).mpr hr
  have hs' : -d.rootReflection b a ∈ d.signedRoots :=
    (d.mem_signedRoots _).mpr (hr.symm.imp_right (by rw [neg_neg]; exact id))
  have h₁ := (d.mem_signedRoots a).mpr (.inl ha)
  have h₂ := (d.mem_signedRoots b).mpr (.inl hb)
  rcases double_pair rank.support.signed hd ha hb hn hev he with ⟨h,h'⟩|⟨h,h'⟩
  · have hn' : -a ∈ d.signedRoots := (d.mem_signedRoots _).mpr (.inr (by rw [neg_neg]; exact ha))
    rw [Data.reflection_apply,h,one_smul,neg_sub,sub_eq_add_neg] at hs'
    have k := sl h₂ hn' hs'
    rw [signedCoroot_neg rank.support.signed h₁,pair_neg,signedCoroot_of_mem_roots d ha,h'] at k
    omega
  rw [Data.reflection_apply,h,neg_smul,one_smul,sub_neg_eq_add,add_comm] at hs
  have k := sl h₂ h₁ hs
  rw [signedCoroot_of_mem_roots d ha,h'] at k
  omega

end
end PhaseTwo.Span
