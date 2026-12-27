import CharTwo.VertexDualityDegree

/-!
# A graded ambient Ext generator from a finite free cover

The cover is equipped with a perfect trace pairing. No equivariance
of the cover or of the chosen trace is required.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    {R : Type} [CommRing R] [Algebra P R] {π : T →ₐ[P] R}
    [Algebra K T] [IsScalarTower K P T] [Algebra K R] [IsScalarTower K P R]
    {U : IndexedAlgebra K P ℤ} {V : IndexedAlgebra K T ℤ} {W : IndexedAlgebra K R ℤ}
    (L : Internal U) (M : Internal V) (N : Internal W)
    (H : Over U V) (hπ : ∀ i t, t ∈ V.space i → π t ∈ W.space i)
    (F : QuotientBy q S π)

include M N hπ F in
omit [IsScalarTower K P T] [IsScalarTower K P R] in
theorem QuotientBy.pure {x : Hom K P R n} {j : ℤ}
    (hx : HasDegree U V j (x.comp π.toLinearMap)) : HasDegree U W j x := by
  intro l a ha
  obtain ⟨t,rfl⟩ := F.onto a
  have he : π (M.proj l t) = π t := by
    refine Eq.trans ?_ (N.fixed ha)
    obtain ⟨s,hs⟩ := M.decompose t
    rw [←hs,map_sum,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M.on_pure (M.homogeneous i t),N.on_pure (hπ _ _ (M.homogeneous i t))]
    split
    · rfl
    exact map_zero _
  rw [←he]
  exact hx _ _ (M.homogeneous _ _)

variable [CharP K 2] {B : Type} [Fintype B] (J : Trace P T B)
    {w : ι → ℤ} {j : ℤ} (hq : ∀ i, q i ∈ V.space (w i)) (hr : Regular q)
    (ht : ∀ i x, x ∈ V.space i → J.tr x ∈ U.space (i+j))

include L M N H hπ F hq hr ht in
omit [IsScalarTower K P R] in
theorem Trace.generator :
    Nonempty (Generator U W S.card (j - ∑ i ∈ S, w i)) := by
  obtain ⟨z,hm,hz⟩ := J.fundamental L M H hq hr ht S
  obtain ⟨x,rfl⟩ := F.cycle hm.closed
  exact ⟨⟨x,F.pure M N hπ hz,F.bijective hm,fun _ e => F.vanishing hm e⟩⟩

end
end CharTwo.Canonical.Ambient
