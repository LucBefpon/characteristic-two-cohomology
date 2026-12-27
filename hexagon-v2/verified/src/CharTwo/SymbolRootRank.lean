import CharTwo.SymbolTorusRank

/-!
# The lower bound from all signed roots and the torus

The set of positive roots is defined using the tangent space of
the positive Borel. Reflection provides a nonzero vector of each
negative weight. These vectors, one per distinct signed root,
are linearly independent modulo the tangent space of the torus.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

def signedRoots : Finset F.P := d.roots ∪ d.roots.image (fun a => -a)

theorem mem_signedRoots (a : F.P) : a ∈ d.signedRoots ↔ a ∈ d.roots ∨ -a ∈ d.roots := by
  rw [signedRoots,Finset.mem_union]
  apply or_congr_right
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rwa [neg_neg]
  · exact fun h => ⟨_,h,neg_neg a⟩

theorem signedRoot_ne (i : d.signedRoots) : i.val ≠ 0 := by
  rcases (d.mem_signedRoots _).mp i.property with h|h
  · exact ((d.positive _).mp h).1
  · exact neg_ne_zero.mp ((d.positive _).mp h).1

theorem signedRoot_exists (i : d.signedRoots) :
    ∃ v : G.lie, v ≠ 0 ∧ F.T.Weight i.val v := by
  rcases (d.mem_signedRoots _).mp i.property with h|h
  · obtain ⟨_,v,_,hv,hw⟩ := (d.positive _).mp h
    exact ⟨_,hv,hw⟩
  · obtain ⟨_,v,_,hv,hw⟩ := (d.positive _).mp h
    obtain ⟨g,hg⟩ := d.reflection_normalizes _ h
    have he := Implements.adjoint hg hw
    rw [d.reflection_neg _ h,neg_neg] at he
    exact ⟨_,(localAdEquiv g).map_ne_zero_iff.mpr hv,he⟩

def signedVector (i : d.signedRoots) : G.lie := (d.signedRoot_exists i).choose

theorem signedVector_ne (i : d.signedRoots) : d.signedVector i ≠ 0 :=
  (d.signedRoot_exists i).choose_spec.1

theorem signedVector_weight (i : d.signedRoots) : F.T.Weight i.val (d.signedVector i) :=
  (d.signedRoot_exists i).choose_spec.2

abbrev RootCoordinates := ↥(subgroupLie F.T.τ.range) × (d.signedRoots → K)

def rootEmbedding : d.RootCoordinates →ₗ[K] G.lie where
  toFun x := x.1.val + ∑ i, x.2 i • d.signedVector i
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,add_smul,
      Finset.sum_add_distrib,add_add_add_comm x.1.val y.1.val]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,Pi.smul_apply,
      RingHom.id_apply,smul_add,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem rootEmbedding_apply (x : d.RootCoordinates) :
    d.rootEmbedding x = x.1.val + ∑ i, x.2 i • d.signedVector i := rfl

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

theorem rootEmbedding_zero (x : d.RootCoordinates) : d.weightProj 0 (d.rootEmbedding x) = x.1 := by
  rw [d.rootEmbedding_apply,map_add,d.weightProj_same (F.T.tangent_weight_zero x.1.property),
    map_sum,Finset.sum_eq_zero,add_zero]
  intro i _
  rw [map_smul,d.weightProj_other (Ne.symm (d.signedRoot_ne i)) (d.signedVector_weight i),
    smul_zero]

theorem rootEmbedding_root (x : d.RootCoordinates) (i : d.signedRoots) :
    d.weightProj i.val (d.rootEmbedding x) = x.2 i • d.signedVector i := by
  rw [d.rootEmbedding_apply,map_add,d.weightProj_other (d.signedRoot_ne i)
    (F.T.tangent_weight_zero x.1.property),zero_add,map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,d.weightProj_same (d.signedVector_weight i)]
  intro j _ hji
  rw [map_smul,d.weightProj_other (show i.val ≠ j.val from
    fun he => hji (Subtype.ext he.symm)) (d.signedVector_weight j),smul_zero]

theorem rootEmbedding_injective : Function.Injective d.rootEmbedding := by
  intro x y he
  apply Prod.ext
  · apply Subtype.ext
    rw [← d.rootEmbedding_zero,← d.rootEmbedding_zero,he]
  · funext i
    apply smul_left_injective K (d.signedVector_ne i)
    change x.2 i • d.signedVector i = y.2 i • d.signedVector i
    rw [← d.rootEmbedding_root,← d.rootEmbedding_root,he]

theorem rootCoordinates_rank :
    Module.finrank K d.RootCoordinates = F.rank + d.signedRoots.card := by
  let := G.finite_lie
  rw [Module.finrank_prod,F.T.lie_rank,Module.finrank_pi,Fintype.card_coe]

theorem root_rank_le : F.rank + d.signedRoots.card ≤ Module.finrank K G.lie := by
  let := G.finite_lie
  rw [← d.rootCoordinates_rank]
  exact LinearMap.finrank_le_finrank_of_injective d.rootEmbedding_injective

end
end CharTwo.AffineGroup.Flag.Data
