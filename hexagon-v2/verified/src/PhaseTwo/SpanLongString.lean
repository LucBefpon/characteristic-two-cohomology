import PhaseTwo.SpanUp

/-! # The action of long simple parameters respects the positive short summand -/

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


variable {B : Block d W} {c : F.P}

theorem Block.long_string (ha : B.long a) (hb : B.short b) {i : ℕ} (hi : 0 < i)
    {v : G.lie} (hv : v ∈ B.core) (hw : F.T.Weight (b + (i : ℤ) • a) v)
    (hn : v ≠ 0) : i = 1 ∧ Lattice.pair b (signedCoroot d a) = -1 := by
  have hpos := signedRoot_metric_pos (B.signed ha.1)
  have hp := metric_pair_signed B.sign (B.signed ha.1) b
  have hl := B.long_short hb ha
  have h₀ : b + (i : ℤ) • a ≠ 0 := by
    intro h
    have h₁ := congrArg (fun x => Lattice.pair x (signedCoroot d a)) h
    simp only [add_pair,smul_pair,pair_signedCoroot_self B.sign (B.signed ha.1),zero_pair] at h₁
    omega
  have he := B.same_norm hb (B.core_support hv hw hn h₀)
  rw [d.metric_add,d.metric_smul,metric_add_right,metric_add_right,
    metric_smul_right,metric_smul_right,d.metric_symm a b] at he
  have h' : (i : ℤ) * ((Lattice.pair b (signedCoroot d a) + (i : ℤ)) * d.metric a a) = 0 := by
    linear_combination (i : ℤ) * hp - he
  have h'' := (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (by omega))).resolve_right hpos.ne'
  omega

theorem Block.long_action (ha : B.long a) (hb : B.short b) {v : G.lie}
    (hw : F.T.Weight b v) (q : F.Parameter a) (t : K) :
    localAd (q.u t) v = v + t • G.model.ad v q.vector := by
  have hhi : ∀ i : ℕ, 1 < i → q.term v i = 0 := by
    intro i hi
    by_contra hn
    have h := B.long_string ha hb (by omega : 0 < i) (B.core_stable.term d
      (d.signedRoot_ne ⟨a,B.signed ha.1⟩) q (B.core_short hb hw) hw i) (q.term_weight hw i) hn
    omega
  rw [CharTwo.Extension.FixedVector.parameter_expansion_exact q v 1 hhi,
    Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,pow_one,
    Parameter.term_zero,Parameter.term_one]

theorem Block.long_step_weight (ha : B.long a) (hb : B.short b) {v : G.lie}
    (hw : F.T.Weight b v) (q : F.Parameter a) (hn : G.model.ad v q.vector ≠ 0) :
    F.T.Weight (signedReflection d a b) (G.model.ad v q.vector) := by
  have h := B.long_string ha hb (by decide : 0 < 1)
    (B.core_stable.term d (d.signedRoot_ne ⟨a,B.signed ha.1⟩) q (B.core_short hb hw) hw 1)
    (q.term_weight hw 1) (by rw [q.term_one]; exact hn)
  rw [signedReflection_apply,h.2,neg_smul,one_smul,sub_neg_eq_add]
  exact hw.ad q.vector_weight

def SimpleSign (d : F.Data) (a : F.P) : Prop :=
  a ∈ simpleRoots d.roots ∨ -a ∈ simpleRoots d.roots

theorem Block.long_simple (ha : B.long a) (hs : SimpleSign d a) (hb : B.short b)
    (hr : b ∈ d.roots) : signedReflection d a b ∈ d.roots := by
  rcases hs with hs|hs
  · rw [signedReflection_eq_rootReflection d (mem_simpleRoots.mp hs).1]
    apply B.rank.1.simple_reflects B.rank.2 hs hr
    intro h
    exact ha.2 (h ▸ hb.2)
  rw [signedReflection_eq_rootReflection_neg B.sign (mem_simpleRoots.mp hs).1]
  apply B.rank.1.simple_reflects B.rank.2 hs hr
  intro h
  exact (B.long_neg ha).2 (h ▸ hb.2)

theorem Block.long_simple_neg (ha : B.long a) (hs : SimpleSign d a) (hb : B.short b)
    (hr : b ∉ d.roots) : signedReflection d a b ∉ d.roots := by
  have k := B.long_simple ha hs (B.short_neg hb) (((d.mem_signedRoots _).mp
    (B.signed hb.1)).resolve_left hr)
  rw [map_neg] at k
  exact fun ht => B.sign.asymmetric ht k

end
end PhaseTwo.Span
