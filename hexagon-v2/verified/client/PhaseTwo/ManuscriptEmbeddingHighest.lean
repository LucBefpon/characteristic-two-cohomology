import PhaseTwo.ManuscriptEmbeddingBorel
import PhaseTwo.ManuscriptEarlyHullNatural

/-!
# A B-stable ideal contains a highest vector and the upper projection lifts its weight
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {I : Ideal R}

theorem BStable.highest (red : G.Reductive) (d : F.Data) (h : BStable F X I) (hn : I ≠ ⊥) :
    ∃ a, ∃ x ∈ I, x ≠ 0 ∧ d.weights.Highest X.rep.onPoints a x := by
  obtain ⟨x,hx,hne⟩ := I.ne_bot_iff.mp hn
  obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
  let M := I.restrictScalars K ⊓ d.W X.rep m
  have ht : ∀ g ∈ d.weights.torus, ∀ y ∈ M, X.rep.onPoints g y ∈ M := by
    rintro _ ⟨t,rfl⟩ y hy
    exact ⟨by rw [X.act_rep];exact h.torus t _ hy.1,(d.split X.rep).level_stable m _ _ hy.2⟩
  have hu : ∀ g ∈ d.weights.upper, ∀ y ∈ M, X.rep.onPoints g y ∈ M := by
    intro g hg y hy
    exact ⟨by rw [X.act_rep];exact h.upper g hg _ hy.1,(d.split X.rep).level_stable m _ _ hy.2⟩
  let good (n : ℕ) := ∃ (i : F.P) (y : R), y ∈ M ∧ y ≠ 0 ∧
    y ∈ d.weight X.rep i ∧ m - d.height i = (n : ℤ)
  have support (x : R) (hx : x ∈ M) (hne : x ≠ 0) :
      ∃ i, (d.split X.rep).proj i x ∈ M ∧ (d.split X.rep).proj i x ≠ 0 := by
    by_contra! hh
    exact hne ((d.split X.rep).zero_of_proj fun i => hh i ((d.split X.rep).proj_mem ht hx i))
  have ex : ∃ n, good n := by
    obtain ⟨i,hi,hni⟩ := support x ⟨hx,hm⟩ hne
    have hw := (d.split X.rep).weight_proj i x
    have hb : d.height i ≤ m := (d.split X.rep).height_le ((d.split X.rep).bound hi.2) hw hni
    exact ⟨(m-d.height i).toNat,i,_,hi,hni,hw,by omega⟩
  obtain ⟨i,y,hy,hy',hw,hi⟩ := Nat.find_spec ex
  refine ⟨i,y,hy.1,hy',hw,fun g hg => ?_⟩
  by_contra h0
  obtain ⟨j,hj,hnj⟩ := support _ (M.sub_mem (hu g hg y hy) hy) (sub_ne_zero.mpr h0)
  let r := d.orderSectionData red
  have up := ((r.parameters.contracts r.positive).rational X.rep).1
  have hlt : d.height i < d.height j := lt_of_not_ge fun hle => hnj (up g hg i y hw j hle)
  have hw' := (d.split X.rep).weight_proj j (X.rep.onPoints g y - y)
  have hb : d.height j ≤ m := (d.split X.rep).height_le ((d.split X.rep).bound hj.2) hw' hnj
  exact Nat.find_min ex (show (m-d.height j).toNat < Nat.find ex by omega)
    ⟨j,_,hj,hnj,hw',by omega⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem principal_stable [Infinite K] {a : F.P} {x : R}
    (h : d.weights.Highest X.rep.onPoints a x) : BStable F X (Ideal.span {x}) := by
  have hs (g : G.Point K) (c : K) (he : X.rep.onPoints g x = c • x) :
      ∀ b ∈ Ideal.span {x}, X.act g b ∈ Ideal.span {x} := by
    intro b hb
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_mul,←X.act_rep g x,he,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  exact ⟨fun t => hs _ _ (h.1 _ ⟨t,rfl⟩),fun g hg => hs g 1 (by rw [one_smul];exact h.2 _ hg)⟩

theorem lift_highest (red : G.Reductive) (d : F.Data) {q : R →ₐ[K] S}
    (he : X.Equivariant Y q)
    (ho : ∀ v : Y.upperFixed F, ∃ u : X.upperFixed F, q u.val = v.val)
    {a : F.P} {y : S} (hy : d.weights.Highest Y.rep.onPoints a y) :
    ∃ x, q x = y ∧ d.weights.Highest X.rep.onPoints a x := by
  have h : Manuscript.Hull.Equivariant X.rep Y.rep q.toLinearMap := by
    intro g x
    rw [X.act_rep,Y.act_rep]
    exact (he.on_act g x).symm
  have h' : Manuscript.Hull.UpperSurjective F X.rep Y.rep q.toLinearMap := by
    intro y hy
    obtain ⟨x,hx⟩ := ho ⟨y,(mem_upperFixed ..).mpr (by
      intro u hu
      rw [← Y.act_rep]; exact hy u hu)⟩
    exact ⟨_,fun u hu => by rw [X.act_rep]; exact (mem_upperFixed ..).mp x.property u hu,hx⟩
  obtain ⟨x,hx,hq⟩ := Manuscript.Hull.highest_surjective h red d h' a y
    ((Manuscript.Hull.highest_iff red).mpr hy)
  exact ⟨x,hq,(Manuscript.Hull.highest_iff red).mp hx⟩

end
end PhaseTwo.ManuscriptEmbedding
