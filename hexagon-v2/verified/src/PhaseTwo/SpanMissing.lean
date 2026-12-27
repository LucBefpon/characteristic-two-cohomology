import PhaseTwo.SpanLevi

/-! # A missing root pairs evenly with each active coroot -/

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


theorem Stable.term_one (hs : Stable G W) (d : F.Data) (ha : a ≠ 0) (q : F.Parameter a)
    {v : G.lie} (hv : v ∈ W) (hw : F.T.Weight b v) :
    G.model.ad v q.vector ∈ W := by
  obtain ⟨N,hN,he⟩ := q.expansion v
  have h : d.weightProj (b+a) (localAd (q.u 1) v) ∈ W :=
    d.adSplit.proj_mem (S := W) (fun t _ _ ht => hs t ht) (hs _ hv) _
  rw [he,map_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))] at h
  · have hw' : F.T.Weight (b+a) (q.term v 1) := by
      simpa only [Nat.cast_one,one_smul] using q.term_weight hw 1
    rwa [one_pow,one_smul,d.weightProj_same hw',q.term_one] at h
  intro i _ hi
  rw [one_pow,one_smul,d.weightProj_other _ (q.term_weight hw i)]
  intro hh
  have ht : (1 : ℤ) • a = (i : ℤ) • a := (one_smul ℤ a).trans (add_left_cancel hh)
  have hc := smul_left_injective ℤ ha ht
  omega

theorem Stable.missing (hs : Stable G W) (red : G.Reductive)
    (hb : b ∈ d.roots) (hm : ¬ Active F W b) {v : G.lie}
    (hv : v ∈ W) (ht : v ∈ subgroupLie F.T.τ.range) :
    F.T.dChar b v = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := ((rank.rootGroups hd).root b hb).plus
  have hn : q.vector ≠ 0 := (rank.spaces hd).plus_nonzero hb
  have h := hs.term_one d ((d.positive _).mp hb).1 q hv (F.T.tangent_weight_zero ht)
  rw [F.T.tangent_ad ht q.vector_weight] at h
  by_contra he
  have hw : q.vector ∈ W := by
    simpa only [inv_smul_smul₀ he] using W.smul_mem (F.T.dChar b v)⁻¹ h
  exact hm ⟨_,hw,hn,q.vector_weight⟩

theorem missing_even (red : G.Reductive) (hs : Stable G W)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (h : Active F W a) (hm : ¬ Active F W b) :
    Even (Lattice.pair b (d.coroot a)) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let r := (rank.rootGroups hd).root a ha
  have he := hs.missing red hb hm (h.coroot red hs ha r) r.coroot_mem
  rw [r.coroot_pair,CharP.intCast_eq_zero_iff K 2] at he
  simpa only [even_iff_two_dvd,Nat.cast_ofNat] using he

theorem bound_of_support (red : G.Reductive) (d : F.Data) (x : Null G)
    (h : ∀ a ∈ d.roots, ∀ b ∈ d.roots, Active F (orbitSpan x.val) a →
      Lattice.pair a (d.coroot b) ≠ 0 → Even (Lattice.pair b (d.coroot a)) →
      Active F (orbitSpan x.val) b) : Bound red x := by
  apply support_bound red d x (orbit_stable x.val)
  rintro b hb ⟨a,ha,hx,he⟩
  by_contra hm
  exact hm (h a ha b hb hx he (missing_even red (orbit_stable x.val) ha hb hx hm))

end
end PhaseTwo.Span
