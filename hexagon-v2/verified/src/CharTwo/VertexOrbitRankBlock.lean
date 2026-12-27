import CharTwo.VertexOrbitRankGrade

/-!
# The torus and the two families of cascade root lines

This block has no component of grade -1 for any cascade coroot.
The grade argument therefore gives independence modulo its entire image.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data
variable [CharP K 2] [Algebra.FiniteType K A]

abbrev OrbitBlock (d : F.Data) :=
  (d.cascade → K) × (Fin F.rank → K) × (d.cascade → K)

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem orbitBlock_dim (d : F.Data) :
    Module.finrank K d.OrbitBlock = d.cascade.card + (F.rank + d.cascade.card) := by
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_coe]

namespace RootGroups
variable (p : d.RootGroups)

def orbitPlus : (d.cascade → K) →ₗ[K] G.lie :=
  Fintype.linearCombination K fun i => (p.member i).plus.vector

def orbitMinus : (d.cascade → K) →ₗ[K] G.lie :=
  Fintype.linearCombination K fun i => (p.member i).minus.vector

def orbitBlockFrame : d.OrbitBlock →ₗ[K] G.lie where
  toFun z := p.orbitPlus z.1 + F.T.orbitAxes z.2.1 + p.orbitMinus z.2.2
  map_add' z t := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel
  map_smul' c z := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]

omit [Algebra.FiniteType K A] in
theorem orbitBlockFrame_apply (z : d.OrbitBlock) :
    p.orbitBlockFrame z = p.orbitPlus z.1 + F.T.orbitAxes z.2.1 + p.orbitMinus z.2.2 := rfl

omit [Algebra.FiniteType K A] in
theorem orbitBlockFrame_positive (u : d.cascade → K) (v : Fin F.rank → K) :
    p.orbitBlockFrame (u,v,0) ∈ subgroupLie F.plus := by
  change p.orbitPlus u + F.T.orbitAxes v + p.orbitMinus 0 ∈ _
  rw [map_zero,add_zero]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((p.member i).plus.vector_in (fun t => ((p.member i).positive t).1))) (F.orbitAxes_positive v)

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
private theorem cascade_ne (i : d.cascade) : i.val ≠ 0 :=
  ((d.positive _).mp (d.recursion.subset i.property)).1

theorem orbitBlockFrame_zero (z : d.OrbitBlock) :
    d.weightProj 0 (p.orbitBlockFrame z) = F.T.orbitAxes z.2.1 := by
  rw [orbitBlockFrame_apply,map_add,map_add,orbitPlus,orbitMinus,
    d.orbit_proj_other (fun i => Ne.symm (cascade_ne i))
      (fun i => (p.member i).plus.vector_weight),
    d.orbit_proj_other (fun i => Ne.symm (neg_ne_zero.mpr (cascade_ne i)))
      (fun i => (p.member i).minus.vector_weight),
    d.weightProj_same (F.T.tangent_weight_zero (F.T.orbitAxes_mem _)),zero_add,add_zero]

theorem orbitBlockFrame_plus (h : p.RootSpaces) (z : d.OrbitBlock) (i : d.cascade) :
    d.weightProj i.val (p.orbitBlockFrame z) = z.1 i • (p.member i).plus.vector := by
  have hn (j : d.cascade) : i.val ≠ -j.val := fun he =>
    h.support.signed.asymmetric (d.recursion.subset j.property)
      (he ▸ d.recursion.subset i.property)
  rw [orbitBlockFrame_apply,map_add,map_add,orbitPlus,orbitMinus,
    d.orbit_proj_same Subtype.val_injective (fun i => (p.member i).plus.vector_weight),
    d.orbit_proj_other hn (fun i => (p.member i).minus.vector_weight),
    d.weightProj_other (cascade_ne i) (F.T.tangent_weight_zero (F.T.orbitAxes_mem _)),
    add_zero,add_zero]

theorem orbitBlockFrame_minus (h : p.RootSpaces) (z : d.OrbitBlock) (i : d.cascade) :
    d.weightProj (-i.val) (p.orbitBlockFrame z) = z.2.2 i • (p.member i).minus.vector := by
  have hn (j : d.cascade) : -i.val ≠ j.val := fun he =>
    h.support.signed.asymmetric (d.recursion.subset i.property)
      (he.symm ▸ d.recursion.subset j.property)
  have hi : Function.Injective (fun j : d.cascade => -j.val) :=
    fun _ _ he => Subtype.ext (neg_injective he)
  rw [orbitBlockFrame_apply,map_add,map_add,orbitPlus,orbitMinus,
    d.orbit_proj_other hn (fun i => (p.member i).plus.vector_weight),
    d.orbit_proj_same hi (fun i => (p.member i).minus.vector_weight),
    d.weightProj_other (neg_ne_zero.mpr (cascade_ne i))
      (F.T.tangent_weight_zero (F.T.orbitAxes_mem _)),zero_add,zero_add]

theorem orbitBlockFrame_injective (h : p.RootSpaces) : Function.Injective p.orbitBlockFrame := by
  intro z t he
  apply Prod.ext
  · funext i
    apply smul_left_injective K (h.plus_nonzero (d.recursion.subset i.property))
    change z.1 i • (p.member i).plus.vector = t.1 i • (p.member i).plus.vector
    rw [← p.orbitBlockFrame_plus h z i,← p.orbitBlockFrame_plus h t i,he]
  apply Prod.ext
  · apply F.T.orbitAxes_injective
    rw [←p.orbitBlockFrame_zero z,←p.orbitBlockFrame_zero t,he]
  funext i
  apply smul_left_injective K (h.minus_nonzero (d.recursion.subset i.property))
  change z.2.2 i • (p.member i).minus.vector = t.2.2 i • (p.member i).minus.vector
  rw [← p.orbitBlockFrame_minus h z i,← p.orbitBlockFrame_minus h t i,he]

theorem orbitBlockFrame_vanish (z : d.OrbitBlock) {a b : F.P}
    (ha : a ∈ d.cascade) (hb : Lattice.pair b (d.coroot a) = -1) :
    d.weightProj b (p.orbitBlockFrame z) = 0 := by
  have hz : b ≠ 0 := fun he => by rw [he,zero_pair] at hb; contradiction
  have h (i : d.cascade) : Lattice.pair i.val (d.coroot a) = 0 ∨
      Lattice.pair i.val (d.coroot a) = 2 := by
    by_cases hi : i.val = a
    · rw [hi]
      exact Or.inr (d.reflection _ (d.recursion.subset ha)).1
    exact Or.inl (d.perpendicular d.recursion (Finset.Subset.refl _) i.property ha hi)
  have hp (i : d.cascade) : b ≠ i.val := by
    intro he
    have hh := h i
    rw [he] at hb
    omega
  have hm (i : d.cascade) : b ≠ -i.val := by
    intro he
    have hh := h i
    rw [he,neg_pair] at hb
    omega
  rw [orbitBlockFrame_apply,map_add,map_add,orbitPlus,orbitMinus,
    d.orbit_proj_other hp (fun i => (p.member i).plus.vector_weight),
    d.orbit_proj_other hm (fun i => (p.member i).minus.vector_weight),
    d.weightProj_other hz (F.T.tangent_weight_zero (F.T.orbitAxes_mem _)),add_zero,add_zero]

theorem orbitBlockFrame_orthogonal (h : p.RootSpaces) (w : d.offCascade → K) (z : d.OrbitBlock)
    (he : G.model.ad (∑ i ∈ d.cascade, p.vectors i) (d.offSource w) = p.orbitBlockFrame z) :
    w = 0 := by
  apply offSource_detect p d.recursion h.support.subsystem (Finset.Subset.refl _)
    (fun i _ => (Finset.mem_sdiff.mp i.property).1)
  intro a ha b hb
  rw [he,p.orbitBlockFrame_vanish z ha hb]

end RootGroups
end Flag.Data
end
end CharTwo.AffineGroup
