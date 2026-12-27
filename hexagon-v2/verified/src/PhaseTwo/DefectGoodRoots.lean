import PhaseTwo.DefectGoodTorus
import Extension.FixedVectorOrbit

/-!
# The paired-root calculation for the involution stabilizer

For roots negated by the longest element, the additive curve q through the
identity has velocity equal to the paired root vector plus its coroot.
On right-invariant functions the paired root vector therefore acts like
the coroot, and its own infinitesimal weight on that coroot is 2 = 0.
For the other roots the paired vector itself integrates into the stabilizer.
-/

namespace PhaseTwo.DefectGood

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : G.Point K} {x : A} {v : G.lie} {γ : F.P} {p : d.RootGroups}

def RightFixed (n : G.Point K) (x : A) : Prop :=
  ∀ g, n * g * n = g → G.regularR g x = x

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem velocity_fixed (hn : n * n = 1) {q : K → G.Point K}
    (hv : HasVelocity q v) (hq : ∀ t, n * q t * n = q t) : localAd n v = v := by
  have he : HasVelocity q (localAd n v) := by
    simpa only [inv_eq_of_mul_eq_one_right hn,hq] using hv.conj n
  apply Subtype.ext
  apply Dual.ext
  intro b
  exact (he b).unique (hv b)

omit [Algebra.FiniteType K A] in
theorem q_velocity (hn : n * n = 1) (hγ : γ ∈ d.roots) (r : d.Root γ)
    (hr : Root.NCompatible n r) :
    HasVelocity (Root.q r) (r.plus.vector + localAd n r.plus.vector + r.corootTangent) := by
  have hn' : localAd n r.plus.vector = r.minus.vector := localAd_parameter_vector_inv hn hr
  have hr' : localAd r.n r.plus.vector = r.minus.vector :=
    localAd_parameter_vector_inv (Root.n_sq r) (Root.n_conj_plus r hγ)
  have he : r.plus.vector + localAd n r.plus.vector + r.corootTangent =
      localAd (r.plus.u 1) r.minus.vector := by
    rw [hn',CharTwo.AffineGroup.Flag.Data.Root.corootTangent,hr',← add_assoc,← add_assoc,add_assoc r.plus.vector,
      lie_add_self,add_zero,add_comm _ r.plus.vector,← add_assoc,lie_add_self,zero_add]
  rw [he]
  unfold Root.q
  simpa only [r.plus.involution] using (parameter_velocity r.minus).conj (r.plus.u 1)

omit [Algebra.FiniteType K A] in
theorem coroot_fixed (hn : n * n = 1) (hγ : γ ∈ d.roots) (r : d.Root γ)
    (hr : Root.NCompatible n r) : localAd n r.corootTangent = r.corootTangent := by
  have h := velocity_fixed hn (q_velocity hn hγ r hr) (hr.q_comm hn hγ)
  rw [map_add,map_add,← localAd_mul,hn,localAd_one,add_comm _ r.plus.vector] at h
  exact add_left_cancel h

theorem opposite_stable (sep : G.separating) (hn : n * n = 1) (hγ : γ ∈ d.roots)
    (r : d.Root γ) (hr : Root.NCompatible n r) (hx : RightFixed n x) :
    Cartier.field G (r.plus.vector + localAd n r.plus.vector) ∈
      (toralDiagonal sep d n).stableAt x := by
  let i : toralFixed F n := ⟨r.corootTangent,r.coroot_mem,coroot_fixed hn hγ r hr⟩
  apply (toralDiagonal sep d n).stable_shift x _ (toralWeight n γ)
    (pair_shift n r.plus.vector_weight) i
  · change F.T.dChar γ r.corootTangent = 0
    rw [r.coroot_pair,(d.reflection _ hγ).1,Int.cast_ofNat,CharTwo.two_eq_zero]
  · have he := field_kill_velocity sep (q_velocity hn hγ r hr)
      (fun t => hx _ (hr.q_comm hn hγ t))
    rw [map_add,LinearMap.add_apply] at he
    change _ = Cartier.field G r.corootTangent x
    exact (eq_neg_of_add_eq_zero_left he).trans (by
      have hc := CharTwo.add_self_eq_zero (1 : K)
      have hx' := congrArg (fun a => a • Cartier.field G r.corootTangent x) hc
      simp only [add_smul,one_smul,zero_smul] at hx'
      exact (eq_neg_of_add_eq_zero_left hx').symm)

theorem exchanged_stable (sep : G.separating) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hγ : γ ∈ d.roots)
    (hne : d.w₀ γ ≠ -γ) (hx : RightFixed p.n x) :
    Cartier.field G ((p.root γ hγ).plus.vector + localAd p.n (p.root γ hγ).plus.vector) ∈
      (toralDiagonal sep d p.n).stableAt x := by
  let fr := buildNCompatFrame p hs hnod hrank himp
  have hn : p.n * p.n = 1 := by
    nth_rw 1 [← (hs.support.strong p).n_inv]
    exact inv_mul_cancel _
  let q := (p.root γ hγ).plus
  let q' := Parameter.conjBy q p.n d.w₀.toLinearMap himp hn rfl
  have hv : localAd p.n q.vector = q'.vector := localAd_parameter_vector_inv hn (fun _ => rfl)
  have he := localAd_exchanged_SStar fr hs hnod hrank hex hw himp hγ hne
  apply (toralDiagonal sep d p.n).stable_shift_zero x _ (toralWeight p.n γ)
    (pair_shift p.n q.vector_weight)
  change Cartier.field G (q.vector + localAd p.n q.vector) x = 0
  rw [hv]
  exact field_kill_velocity sep ((parameter_velocity q).mul (parameter_velocity q'))
    (fun t => hx _ (he.2.1 t))

theorem paired_stable (sep : G.separating) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap) (hγ : γ ∈ d.roots)
    (hv : F.T.Weight γ v) (hx : RightFixed p.n x) :
    Cartier.field G (v + localAd p.n v) ∈ (toralDiagonal sep d p.n).stableAt x := by
  have h : ∃ r : d.Root γ, Cartier.field G (r.plus.vector + localAd p.n r.plus.vector) ∈
      (toralDiagonal sep d p.n).stableAt x := by
    by_cases hγ' : d.w₀ γ = -γ
    · have hn : p.n * p.n = 1 := by
        nth_rw 1 [← (hs.support.strong p).n_inv]
        exact inv_mul_cancel _
      let fr := buildNCompatFrame p hs hnod hrank himp
      have ha : γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hγ,hγ'⟩
      exact ⟨fr.root γ ha,opposite_stable sep hn hγ _ (fr.compat γ ha) hx⟩
    · exact ⟨p.root γ hγ,exchanged_stable sep hs hnod hrank hex hw himp hγ hγ' hx⟩
  obtain ⟨r,hr⟩ := h
  obtain ⟨c,rfl⟩ := hrank.spans ((d.positive _).mp hγ).1 r.plus.vector_weight
    (r.plus_vector hs.support hnod hγ) hv
  rw [map_smul,← smul_add,map_smul]
  exact ((toralDiagonal sep d p.n).stableAt x).smul_mem _ hr

end
end PhaseTwo.DefectGood
