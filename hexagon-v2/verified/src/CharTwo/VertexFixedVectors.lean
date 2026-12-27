import CharTwo.VertexMatrixRestriction

/-!
# Equivalent intrinsic tests for a unipotent subgroup

The coaction fixed-vector criterion can be tested on all nonzero
representations or just the finite-dimensional ones. Over the geometric
field, a smooth subgroup meets this criterion precisely when every
element acts unipotently in a faithful matrix realization. In that case
the action in every finite representation is simultaneously
unitriangular after all extensions of scalars.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem Representation.finite_subrepresentation (V : G.Representation M) (x : M) :
    ∃ W : Submodule K M, x ∈ W ∧ Module.Finite K W ∧
      ∃ Y : G.Representation W, Y.Intertwines V W.subtype := by
  let T : G.Dual →ₗ[K] M := {
    toFun u := V.action u x
    map_add' u v := by rw [map_add,LinearMap.add_apply]
    map_smul' c u := by rw [map_smul,LinearMap.smul_apply];rfl }
  have hx : x ∈ T.range := ⟨1,by change V.action 1 x = x;rw [map_one,one_apply_eq_self]⟩
  refine ⟨T.range,hx,?_,Representation.induce V T.range.subtype T.range.subtype_injective ?_⟩
  · obtain ⟨s,hs⟩ := TensorProduct.exists_finset (V.coact x)
    let F := Prod.fst '' (s : Set (M × A))
    let := Module.Finite.span_of_finite K (show F.Finite from s.finite_toSet.image _)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span K F)
    rintro _ ⟨u,rfl⟩
    change Bar.FiniteGroup.slice u.lin (V.coact x) ∈ _
    rw [hs,map_sum]
    apply Submodule.sum_mem
    rintro ⟨m,a⟩ ha
    rw [Bar.FiniteGroup.slice_simple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m,a),ha,rfl⟩)
  intro u y
  rw [Submodule.range_subtype]
  obtain ⟨v,hv⟩ := y.property
  refine ⟨u*v,?_⟩
  change V.action (u*v) x = V.action u y.val
  rw [map_mul,mul_apply_eq_comp]
  exact congrArg (V.action u) hv

theorem fixedVectors_iff_all (G : AffineGroup K A) :
    G.FixedVectors ↔ ∀ (M : Type) [AddCommGroup M] [Module K M] [Nontrivial M]
      (V : G.Representation M), ∃ x : M, x ≠ 0 ∧ V.coact x = x ⊗ₜ[K] (1 : A) := by
  constructor
  · intro h M _ _ _ V
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨W,hw,hfin,Y,hy⟩ := V.finite_subrepresentation x
    let := hfin
    let : Nontrivial W := ⟨⟨x,hw⟩,0,fun e => hx (congrArg Subtype.val e)⟩
    obtain ⟨z,hz,he⟩ := h _ Y
    refine ⟨W.subtype z,fun e => hz (Subtype.ext e),?_⟩
    rw [hy,he,TensorProduct.map_tmul,LinearMap.id_apply]
  exact fun h _ _ _ _ _ => h _

theorem FixedVectors.unitriangular (h : G.FixedVectors) [Module.Finite K M]
    (V : G.Representation M) : V.Unitriangular := V.unitriangular h

theorem FixedVectors.unipotent_matrices (h : D.FixedVectors) (f : D.Hom G)
    [Module.Finite K M] (V : G.Representation M) (S : Type) [CommRing S] [Algebra K S]
    (g : D.Point S) : (V.onTest S (f.point g)-1)^(Module.finrank K M) = 0 := by
  rw [←V.pull_test]
  exact (h.unitriangular _).power g

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Hom.ClosedImmersion.fixed_iff_ground {f : D.Hom G} (hf : f.ClosedImmersion)
    (hg : G.separating) (hd : D.separating) :
    D.FixedVectors ↔ G.Unipotent (f.point (R := K)).range := by
  let := hf.finite_type
  constructor
  · intro h
    obtain ⟨M,hm,V,hv,_⟩ := finite_matrix_embedding hg
    let := hm
    rintro _ ⟨g,rfl⟩
    exact (hv.test_nilpotent_iff _).mp ⟨_,h.unipotent_matrices f V K g⟩
  intro h
  apply fixedVectors_of_unipotent hd
  intro g _
  obtain ⟨n,hn⟩ := h _ ⟨g,rfl⟩
  exact ⟨n,hf.injective (by rw [map_pow,hn,map_one])⟩

theorem Hom.ClosedImmersion.fixed_iff {f : D.Hom G} (hf : f.ClosedImmersion)
    (hg : G.separating) (hd : D.separating) :
    D.FixedVectors ↔ f.SchemeUnipotent :=
  (hf.fixed_iff_ground hg hd).trans (f.schemeUnipotent_iff hg hd).symm

theorem fixedVectors_iff_unitriangular (hd : G.separating) :
    G.FixedVectors ↔ ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M)
      (V : G.Representation M), Module.Finite K M ∧ V.MatrixEmbedding ∧ V.Unitriangular := by
  constructor
  · intro h
    obtain ⟨W,hw,V,hv,_⟩ := finite_matrix_embedding hd
    let := hw
    exact ⟨W,inferInstance,inferInstance,V,hw,hv,h.unitriangular V⟩
  rintro ⟨M,_,_,V,_,hv,hu⟩
  apply fixedVectors_of_unipotent hd
  intro g _
  exact (hv.test_nilpotent_iff g).mp ⟨_,hu.power g⟩

end
end CharTwo.AffineGroup
