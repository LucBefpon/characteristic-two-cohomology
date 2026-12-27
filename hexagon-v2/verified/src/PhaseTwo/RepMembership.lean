import PhaseTwo.RepSubtorus

/-!
# The normalizer representative belongs to the connected centralizer

The pointwise stabilizer of a dominant cocharacter is generated on the
normalizer by the torus and the reflections in perpendicular simple roots.
Choose a point of greatest height in the prescribed coset and improve it
by right multiplication at any simple descent. The final Weyl action is
trivial, so the full torus centralizer result applies.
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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem positives_of_simple (hs : d.RootSupport) {m : G.Point K}
    {v : F.P ≃ₗ[ℤ] F.P} (hm : F.Implements m v.toLinearMap)
    (hp : ∀ a ∈ simpleRoots d.roots, v a ∈ d.roots) :
    ∀ a ∈ d.roots, v a ∈ d.roots := by
  have h := root_induction hs.positive (fun a => 0 ≤ d.height (v a))
    (by rw [map_zero,d.height_zero])
    (fun a b ha hb => by rw [map_add,d.height_add]; exact add_nonneg ha hb)
    (fun a ha => (hs.positive _ (hp _ ha)).le)
  intro a ha
  rcases moved_root hs ha hm with he|he
  · exact he
  have h₁ := h a ha
  have h₂ := hs.positive _ he
  rw [height] at h₁
  rw [height,neg_pair] at h₂
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem descent_perpendicular {μ : F.Y} (hd : DominantCochar d μ)
    {v : F.P ≃ₗ[ℤ] F.P} (hv : Preserves v μ) {a : F.P} (ha : a ∈ d.roots)
    (hneg : -v a ∈ d.roots) : Lattice.pair a μ = 0 := by
  have h₁ := hd _ ha
  have h₂ := hd _ hneg
  rw [neg_pair,hv a] at h₂
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reflection_preserves {μ : F.Y} {a : F.P} (ha : a ∈ d.roots)
    (h : Lattice.pair a μ = 0) : Preserves (reflEquiv d a ha) μ := by
  intro i
  rw [refl_apply,sub_pair,smul_pair,h,mul_zero,sub_zero]

theorem normalizer_in (red : G.Reductive) {μ : F.Y} (hd : DominantCochar d μ)
    (H : Subgroup (G.Point K)) (ht : F.T.τ.range ≤ H)
    (hr : ∀ a ∈ d.roots, Lattice.pair a μ = 0 → ∃ r : d.Root a, r.n ∈ H)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : Preserves w μ) : n ∈ H := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let P : G.Point K → Prop := fun m => n⁻¹ * m ∈ H ∧
    ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap ∧ Preserves v μ
  have hp : P n := ⟨by rw [inv_mul_cancel]; exact H.one_mem,w,hn,hw⟩
  obtain ⟨m,⟨hcos,u,hu,hu'⟩,v,hm,hmax⟩ := minimum_realized F P
    (fun z => -d.height (z d.rootSum)) ⟨n,hp,w,hn⟩
  have he : u = v := LinearEquiv.ext fun i => DFunLike.congr_fun (hu.unique hm) i
  subst u
  have hpos : ∀ a ∈ simpleRoots d.roots, v a ∈ d.roots := by
    intro a ha
    have ha' := (mem_simpleRoots.mp ha).1
    rcases moved_root rank.support ha' hm with h|h
    · exact h
    have hzero := descent_perpendicular hd hu' ha' h
    obtain ⟨r,hr'⟩ := hr _ ha' hzero
    let s := reflEquiv d a ha'
    have hmr : F.Implements (m * r.n) (s.trans v).toLinearMap := hm.mul r.implements
    have hp' : P (m * r.n) := by
      refine ⟨by rw [← mul_assoc]; exact H.mul_mem hcos hr',s.trans v,hmr,fun i => ?_⟩
      exact (hu' (s i)).trans (reflection_preserves ha' hzero i)
    have hle := neg_le_neg_iff.mp (hmax _ hp' _ hmr)
    exact ((right_increases rank.support ha' h).not_ge hle).elim
  have hv : v.toLinearMap = 1 :=
    LinearMap.ext (preserves_pos_id red d hm (positives_of_simple rank.support hm hpos))
  rw [hv] at hm
  have hm' := ht (torus_of_id red d hm)
  exact H.inv_mem_iff.mp ((H.mul_mem_cancel_right hm').mp hcos)

theorem normalizer_subcentral (red : G.Reductive) {μ : F.Y} (hd : DominantCochar d μ)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    (hπ : ∀ a, π a = 0 ↔ Lattice.pair a μ = 0)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hw : Preserves w μ) : n ∈ (subtorus F.T hs).central ⊤ := by
  let := red.domain
  obtain ⟨rank,hd'⟩ := root_structure K G red F d
  apply normalizer_in red hd _ (torus_subcentral F.T hs) _ hn hw
  intro a ha hzero
  exact ⟨_,reflection_subcentral hs ((hπ _).mpr hzero) ((rank.rootGroups hd').root a ha)⟩

end PhaseTwo.Rep
