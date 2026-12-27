import PhaseTwo.SpanNoncommuting

/-! # The central direction of a family of mutually orthogonal short roots -/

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

theorem torus_shift (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.signedRoots)
    (q : F.Parameter a) (t : K) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) :
    localAd (q.u t) v = v + t • (F.T.dChar a v • q.vector) := by
  have hhi : ∀ i : ℕ, 1 < i → q.term v i = 0 := by
    intro i hi
    apply CharTwo.Extension.Rigidity.signed_multiple_zero hs hd ha i hi
    simpa only [zero_add] using q.term_weight (F.T.tangent_weight_zero hv) i
  rw [CharTwo.Extension.FixedVector.parameter_expansion_exact q v 1 hhi,
    Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,pow_one,
    Parameter.term_zero,Parameter.term_one,F.T.tangent_ad hv q.vector_weight]

theorem torus_fixed (red : G.Reductive) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range)
    (hz : ∀ a ∈ d.signedRoots, F.T.dChar a v = 0) (g : G.Point K) : localAd g v = v := by
  let := red.domain
  obtain ⟨r,hd⟩ := root_structure K G red F d
  have fix (a) (ha : a ∈ d.signedRoots) (q : F.Parameter a) (t : K) :
      localAd (q.u t) v = v := by
    rw [torus_shift r.support hd ha q t hv,hz _ ha,zero_smul,smul_zero,add_zero]
  apply by_simple red (r.rootGroups hd) (fun y => localAd y v = v) (localAd_one v) _ _ g
  · intro t _ h
    rw [localAd_mul,h,F.T.tangent_weight_zero hv,character_zero,Units.val_one,one_smul]
  intro i t _ h
  have ha := (d.mem_signedRoots _).mpr (.inl (node_root i))
  rw [localAd_mul,localAd_mul,h]
  exact ⟨fix _ ha _ _,fix _ (signed_neg ha) _ _⟩

theorem Block.short_pair (h : B.sparse) (ha : B.short a) (hb : b ∈ d.signedRoots) :
    Even (Lattice.pair b (signedCoroot d a)) := by
  have hx := B.signed ha.1
  by_cases hi : B.inside b
  · by_cases hm : Active F W b
    · by_cases hp : b = a
      · rw [hp,pair_signedCoroot_self B.sign hx]
        exact ⟨1,rfl⟩
      by_cases hn : b = -a
      · rw [hn,neg_pair,pair_signedCoroot_self B.sign hx]
        exact ⟨-1,rfl⟩
      have he := metric_pair_signed B.sign hx b
      rw [h ⟨hi,hm⟩ ha hp hn,mul_zero] at he
      rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos hx).ne']
      exact ⟨0,by simp⟩
    rw [B.mixed_pair ha ⟨hi,hm⟩]
    exact even_two_mul _
  have he := metric_pair_signed B.sign hx b
  rw [d.metric_symm b a,B.outside ha.1 hb hi,mul_zero] at he
  rw [(mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos hx).ne']
  exact ⟨0,by simp⟩

variable (D : LineData B)

def LineData.h := D.r.corootTangent

omit [Algebra.FiniteType K A] in
theorem LineData.h_mem : D.h ∈ subgroupLie F.T.τ.range := D.r.coroot_mem

theorem LineData.h_fixed (h : B.sparse) (g : G.Point K) : localAd g D.h = D.h := by
  apply torus_fixed (d := d) B.red D.h_mem _ g
  intro a ha
  have he := B.short_pair h D.peak.short ha
  rw [signedCoroot_of_mem_roots d D.peak.root] at he
  rw [LineData.h,D.r.coroot_pair,CharP.intCast_eq_zero_iff]
  simpa only [Nat.cast_ofNat,← even_iff_two_dvd] using he

theorem LineData.bracket : G.model.ad D.e D.f = D.h := by
  rw [G.model.ad_symm]
  exact D.r.coroot_bracket D.peak.root

end
end PhaseTwo.Span
