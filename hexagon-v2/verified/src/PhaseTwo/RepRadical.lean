import PhaseTwo.RepMembership

/-!
# Ruling out a connected normal unipotent subgroup

The torus normalizes the unipotent subgroup N of the candidate Levi.
Every unipotent point of the product T N already belongs to N. A nonzero
root tangent in T N would integrate to a parameter contained in N. Its
opposite also lies in N, since the associated reflection normalizes N.
This contradicts the rank-one Gauss formula.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open scoped Pointwise

variable {N H : Subgroup (G.Point K)}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem unipotent_product {r : ℕ} (T : G.Torus r) (hn : Hull.Normalizes T.τ.range N)
    (hu : G.Unipotent N) {g : G.Point K} (hg : g ∈ unipotents (T.τ.range ⊔ N)) :
    g ∈ N := by
  obtain ⟨hg,k,hk⟩ := hg
  change g ∈ ((T.τ.range ⊔ N : Subgroup (G.Point K)) : Set (G.Point K)) at hg
  rw [hn.product] at hg
  obtain ⟨t,ht,u,hu',rfl⟩ := hg
  have hp (n : ℕ) : ∃ v ∈ N, (t * u) ^ n = t ^ n * v := by
    induction n with
    | zero => exact ⟨1,N.one_mem,by rw [pow_zero,pow_zero,one_mul]⟩
    | succ n ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨_,N.mul_mem (hn _ (T.τ.range.inv_mem ht) _ hv) hu',?_⟩
      rw [pow_succ,he,pow_succ]
      simp only [inv_inv,mul_assoc,mul_inv_cancel_left]
  obtain ⟨v,hv,he⟩ := hp (2^k)
  rw [hk,eq_comm,mul_eq_one_iff_eq_inv] at he
  have ht' : t ^ (2^k : ℕ) ∈ N := he ▸ N.inv_mem hv
  have ht₀ := T.no_unipotent (T.τ.range.pow_mem ht _) (hu _ ht')
  change t * u ∈ N
  rw [T.no_unipotent ht ⟨k,ht₀⟩,one_mul]
  exact hu'

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem normalized_ad {g : G.Point K} (h : ∀ y ∈ H, g * y * g⁻¹ ∈ H)
    {v : G.lie} (hv : v ∈ subgroupLie H) : localAd g v ∈ subgroupLie H := by
  intro a ha
  rw [localAd,Hom.tangent_apply]
  apply hv
  intro y hy
  rw [← Hom.point_eval,conjugate_at,inv_inv]
  exact ha _ (h y hy)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reflection_normalizes_product {a : F.P} (q : d.Root a)
    (hn : Hull.Normalizes F.T.τ.range N)
    (hq : ∀ y ∈ N, q.n * y * q.n⁻¹ ∈ N) :
    ∀ y ∈ F.T.τ.range ⊔ N, q.n * y * q.n⁻¹ ∈ F.T.τ.range ⊔ N := by
  intro y hy
  change y ∈ ((F.T.τ.range ⊔ N : Subgroup (G.Point K)) : Set (G.Point K)) at hy
  rw [hn.product] at hy
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := hy
  obtain ⟨s,he,_⟩ := q.implements t
  have ht : q.n * F.T.τ t * q.n⁻¹ ∈ F.T.τ.range := by
    rw [q.inv] at he ⊢
    exact ⟨s,he.symm⟩
  have hm := (F.T.τ.range ⊔ N : Subgroup (G.Point K)).mul_mem
    ((show F.T.τ.range ≤ F.T.τ.range ⊔ N from le_sup_left) ht)
    ((show N ≤ F.T.τ.range ⊔ N from le_sup_right) (hq u hu))
  simpa only [mul_assoc,inv_mul_cancel_left] using hm

theorem radical_parameter (rank : d.RootRank) (hd : d.NoDouble)
    (hn : Hull.Normalizes F.T.τ.range N) (hc : G.Connected (N : Set (G.Point K)))
    (hj : G.Closed (N : Set (G.Point K))) (hu : G.Unipotent N)
    {a : F.P} (ha : a ∈ d.signedRoots) {v : G.lie}
    (hv : v ∈ subgroupLie (F.T.τ.range ⊔ N)) (hw : F.T.Weight a v) (hne : v ≠ 0)
    (q : F.Parameter a) (x : K) : q.u x ∈ N := by
  obtain ⟨c,he⟩ := rank.spans (d.signedRoot_ne ⟨_,ha⟩) hw hne q.vector_weight
  have hq : q.vector ∈ subgroupLie (F.T.τ.range ⊔ N) := by
    rw [he]
    exact Submodule.smul_mem _ _ hv
  apply unipotent_product F.T hn hu
  exact q.unipotent (rank.support.parameter_mem hd ha le_sup_left
    (Hull.connected_sup F.T.connected_points hc)
    (hn.closed_sup F.T.closed F.T.connected_points hj hc) q hq) x

theorem radical_impossible (rank : d.RootRank) (hd : d.NoDouble)
    (hn : Hull.Normalizes F.T.τ.range N) (hc : G.Connected (N : Set (G.Point K)))
    (hj : G.Closed (N : Set (G.Point K))) (hu : G.Unipotent N)
    {a : F.P} (ha : a ∈ d.roots) {v : G.lie}
    (hv : v ∈ subgroupLie (F.T.τ.range ⊔ N)) (hw : F.T.Weight a v) (hne : v ≠ 0)
    (q : d.Root a) (hq : ∀ y ∈ N, q.n * y * q.n⁻¹ ∈ N) : False := by
  have hw' := q.implements.adjoint hw
  rw [d.reflection_neg _ ha] at hw'
  have hv' := normalized_ad (reflection_normalizes_product q hn hq) hv
  exact q.not_unipotent ha hu
    (radical_parameter rank hd hn hc hj hu (positive_signed ha) hv hw hne q.plus)
    (radical_parameter rank hd hn hc hj hu (negative_signed ha) hv' hw'
      ((localAdEquiv q.n).map_ne_zero_iff.mpr hne) q.minus)

theorem central_no_radical (red : G.Reductive) (d : F.Data)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    (hN : N ≤ (subtorus F.T hs).central ⊤)
    (hn : Hull.Normalizes ((subtorus F.T hs).central ⊤) N)
    (hc : G.Connected (N : Set (G.Point K))) (hj : G.Closed (N : Set (G.Point K)))
    (hu : G.Unipotent N) : N = ⊥ := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have ht := torus_subcentral F.T hs
  have hn' : Hull.Normalizes F.T.τ.range N := fun x hx => hn x (ht hx)
  have hle : F.T.τ.range ⊔ N ≤ F.T.τ.range := by
    apply F.T.generate (Hull.connected_sup F.T.connected_points hc)
      (le_inf le_sup_left le_rfl) rank.central
    intro a ha v hv hne hw
    have he := subcentral_weight F.T hs (Hull.lie_le (sup_le ht hN) hv) hw hne
    exfalso
    rcases rank.support a ha v hne hw with h|h
    · let r := p.root a h
      exact radical_impossible rank hd hn' hc hj hu h hv hw hne r
        (hn _ (reflection_subcentral hs he r))
    let r := p.root (-a) h
    have hr := hn _ (reflection_subcentral hs (show π (-a) = 0 by rw [map_neg,he,neg_zero]) r)
    have hv' := normalized_ad (reflection_normalizes_product r hn' hr) hv
    have hw' := r.implements.adjoint (show F.T.Weight (- -a) v by rw [neg_neg]; exact hw)
    rw [map_neg,d.reflection_neg _ h,neg_neg] at hw'
    exact radical_impossible rank hd hn' hc hj hu h hv' hw'
      ((localAdEquiv r.n).map_ne_zero_iff.mpr hne) r hr
  exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
    F.T.no_unipotent (hle ((show N ≤ F.T.τ.range ⊔ N from le_sup_right) hx)) (hu _ hx)

end PhaseTwo.Rep
