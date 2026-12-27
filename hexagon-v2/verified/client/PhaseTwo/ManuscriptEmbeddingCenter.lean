import PhaseTwo.ManuscriptEmbeddingOrder
import PhaseTwo.ManuscriptEmbeddingSpan
import PhaseTwo.ManuscriptEmbeddingDeterminant

/-!
# Compatibility at a generic invariant center

The subalgebra can be a non-Noetherian pullback along specialization.
The ideal can be the whole ring or the ideal of the center.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {v z : R}
    [IsDomain R] [CharP R 2] [Algebra R E] [IsFractionRing R E] [IsScalarTower K R E]
    {T : Subalgebra K E} {I : Ideal T} {D : E →+ E}

structure Center (X : G.AlgebraAction R) (T : Subalgebra K E) (I : Ideal T) : Prop where
  normal : ∀ y : E, IsIntegral T y → y ∈ T
  unit : ∀ a : T, a ∉ I → IsUnit a
  stable : Invariant X (T : Set E)
  ideal : Invariant X (idealSet I)

theorem Frame.center (f : Frame p X j C v z) (red : G.Reductive) (hd : Extension C D)
    (c : Center X T I) {x : E} (hx : x ∈ idealSet I) :
    sectionMap D (algebraMap R E z) x ∈ idealSet I := by
  let V := Submodule.span T (ManuscriptEmbedding.translates X E v)
  let W := Submodule.span T (ManuscriptEmbedding.translates X E z)
  let N := V ⊔ W
  have hv : algebraMap R E v ∈ N := (show V ≤ N from le_sup_left) (Submodule.subset_span (translates_mem v))
  have hvne : algebraMap R E v ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp f.nonzero
  have fg : N.FG := (fg_translates (X := X) T v).sup (fg_translates (X := X) T z)
  have hs : ∀ a ∈ ManuscriptEmbedding.translates X E v ∪ ManuscriptEmbedding.translates X E z, a^2 ∈ V*N := by
    rintro _ (⟨g,rfl⟩|⟨g,rfl⟩)
    · have hm : algebraMap R E (X.act g v) ∈ V := Submodule.subset_span (stable_translates g v)
      rw [sq]
      exact Submodule.mul_mem_mul hm (show _ ∈ N from (show V ≤ N from le_sup_left) hm)
    rw [←map_pow,←map_pow,f.square,map_mul,map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span (stable_translates g v))
      (show _ ∈ N from (show V ≤ N from le_sup_left) (Submodule.subset_span ⟨g*p.n,?_⟩))
    simp only [X.act_mul,AlgHom.comp_apply]
  have hn : N = Submodule.span T (ManuscriptEmbedding.translates X E v ∪ ManuscriptEmbedding.translates X E z) := by rw [Submodule.span_union]
  obtain ⟨k,hk⟩ := reduction hn (show V ≤ N from le_sup_left) fg hs
  have sep := G.separating_of_smooth red.smooth
  have hn' : Invariant X (N : Set E) :=
    (c.stable.span sep v).union_span (c.stable.span sep z)
  have hi : Invariant X (↑(I • N) : Set E) := c.ideal.product hn'
  have hy : algebraMap R E z * x ∈ I • N := by
    obtain ⟨hx,hx'⟩ := hx
    rw [mul_comm]
    exact Submodule.smul_mem_smul hx' (show algebraMap R E z ∈ N from
      (show W ≤ N from le_sup_right) (Submodule.subset_span (translates_mem z)))
  let t := sectionMap D (algebraMap R E z) x
  have hV : ∀ a ∈ V, t^2*a ∈ I • N := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨g,rfl⟩ := h
      exact f.translates red hd ((I • N).restrictScalars K) hi.lie hi.group hy g
    | zero => rw [mul_zero]; exact (I • N).zero_mem
    | add _ _ _ _ ha hb => rw [mul_add];exact (I • N).add_mem ha hb
    | smul b a _ ha => rw [mul_smul_comm];exact (I • N).smul_mem b ha
  exact local_cancel I c.unit c.normal (fg.pow _)
    (Submodule.pow_mem_pow N hv (k+1)) (pow_ne_zero _ hvne) (reduce_action hV hk)

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem Center.top (c : Center X T I) : Center X T ⊤ := by
  have he : idealSet (⊤ : Ideal T) = (T : Set E) := by
    ext x
    exact ⟨fun ⟨h,_⟩ => h,fun h => ⟨h,Submodule.mem_top⟩⟩
  exact ⟨c.normal,fun _ h => (h Submodule.mem_top).elim,c.stable,he.symm ▸ c.stable⟩

theorem Frame.regular (f : Frame p X j C v z) (red : G.Reductive) (hd : Extension C D)
    (c : Center X T I) {x : E} (hx : x ∈ T) : sectionMap D (algebraMap R E z) x ∈ T :=
  (f.center red hd c.top (show x ∈ idealSet (⊤ : Ideal T) from ⟨hx,Submodule.mem_top⟩)).choose

end
end PhaseTwo.ManuscriptEmbedding
