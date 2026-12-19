import CharTwo.SymbolRootRank

/-!
# Dimension criterion for the root frame

The reverse inequality on the dimension of the Lie algebra suffices
for torus self-centralization, full adjoint support, and one-dimensional
nonzero weight spaces. In particular no generation, big cell or normalizer
hypothesis is needed beyond the flag data and rank-one parameter choices.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

/-- A numerical upper bound using the distinct signed tangent roots. -/
def RootRank (d : F.Data) : Prop :=
  Module.finrank K G.lie ≤ F.rank + d.signedRoots.card

namespace RootRank
variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A] (h : d.RootRank)
include h

theorem onto : Function.Surjective d.rootEmbedding := by
  let := G.finite_lie
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp d.rootEmbedding_injective
  rw [d.rootCoordinates_rank]
  exact le_antisymm d.root_rank_le h

theorem central : F.T.SelfCentralizing := by
  intro v hv
  obtain ⟨x,rfl⟩ := h.onto v
  rw [← d.weightProj_same hv,d.rootEmbedding_zero]
  exact x.1.property

theorem support : d.RootSupport := by
  intro a ha v hv hw
  obtain ⟨x,rfl⟩ := h.onto v
  apply (d.mem_signedRoots _).mp
  by_contra hh
  apply hv
  rw [← d.weightProj_same hw,d.rootEmbedding_apply,map_add,
    d.weightProj_other ha (F.T.tangent_weight_zero x.1.property),zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,d.weightProj_other (show a ≠ i.val from
    fun he => hh (he.symm ▸ i.property)) (d.signedVector_weight i),smul_zero]

theorem dimension : Module.finrank K G.lie = F.rank + 2*d.N := by
  have hd : Disjoint d.roots (d.roots.image (fun a => -a)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact h.support.signed.asymmetric ha hx
  have he := le_antisymm (show Module.finrank K G.lie ≤ _ from h) d.root_rank_le
  rwa [signedRoots,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _
    (fun _ _ hxy => neg_injective hxy),← two_mul] at he

theorem weight (i : d.signedRoots) (v : G.lie) (hv : F.T.Weight i.val v) :
    ∃ c : K, v = c • d.signedVector i := by
  obtain ⟨x,rfl⟩ := h.onto v
  exact ⟨x.2 i,(d.weightProj_same hv).symm.trans (d.rootEmbedding_root x i)⟩

theorem spans {i : F.P} {x v : G.lie} (hi : i ≠ 0) (hx : F.T.Weight i x) (hn : x ≠ 0)
    (hv : F.T.Weight i v) : ∃ c : K, v = c • x := by
  let j : d.signedRoots := ⟨i,(d.mem_signedRoots _).mpr (h.support _ hi _ hn hx)⟩
  obtain ⟨b,hb⟩ := h.weight j _ hx
  obtain ⟨c,hc⟩ := h.weight j _ hv
  have hn' : b ≠ 0 := fun he => hn (by rw [hb,he,zero_smul])
  exact ⟨c/b,by rw [hb,smul_smul,div_mul_cancel₀ _ hn',hc]⟩

variable (r : ∀ a ∈ d.roots, d.Root a)

def frame (hn : ∀ a (ha : a ∈ d.roots), (r a ha).plus.vector ≠ 0) : d.RootFrame where
  root := r
  support := h.support
  spans a ha _ hv :=
    h.spans ((d.positive a).mp ha).1 (r a ha).plus.vector_weight (hn _ ha) hv

def reducedFrame (hr : d.NoDouble) : d.RootFrame :=
  h.frame r (fun _ ha => (r _ ha).plus_vector h.support hr ha)

variable [IsAlgClosed K]

def parameters (hr : d.NoDouble) : d.RootGroups :=
  (h.reducedFrame r hr).parameters h.central

theorem rootSpaces (hr : d.NoDouble) : (h.parameters r hr).RootSpaces :=
  (h.reducedFrame r hr).rootSpaces h.central

end RootRank
end
end CharTwo.AffineGroup.Flag.Data
