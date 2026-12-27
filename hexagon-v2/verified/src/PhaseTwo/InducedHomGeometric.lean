import PhaseTwo.HeightCommutantGeometric

/-! # Homomorphisms between geometric costandard modules at comparable heights -/
namespace PhaseTwo.InducedHom
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L A : Type} [Field L] [Infinite L] [CommRing A] [Algebra L A]
    {G : AffineGroup L A} {F : G.Flag} {d : F.Data} {a b : F.P}

theorem evaluation (p : d.SectionData) {a b : F.P} {f : d.nabla b}
    (hf : f ∈ d.weights.eig (inducedAct d.weights b) a) (hn : f ≠ 0)
    (hh : d.height b ≤ d.height a) : f.val 1 ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := f.property.1
  change G.regular x = f.val at hx
  have he : x ∈ d.weights.eig G.regularL a := by
    intro t ht
    apply p.big.regular_injective
    funext g
    rw [G.regular_left,map_smul,hx,Pi.smul_apply,smul_eq_mul]
    exact congrArg (fun y : d.nabla b => y.val g) (hf t ht)
  have hm : x ∈ G.m ^ 1 := by
    rw [pow_one]
    change G.regular x 1 = 0
    rwa [hx]
  have hne : x ≠ 0 := by
    intro h
    apply hn
    apply Subtype.ext
    rw [← hx,h,map_zero]
    rfl
  have hu := inducedSpace_eig_order p.big (p.parameters.contracts p.positive)
    (d.mem_inducedSpace.mpr (hx.symm ▸ f.property)) he hne hm
  omega


theorem geometric_zero (p : d.SectionData) (hh : d.height a ≤ d.height b)
    (hn : a ≠ b) (T : d.nabla a →ₗ[L] d.nabla b)
    (he : ∀ g x, T (inducedAct d.weights a g x) = inducedAct d.weights b g (T x)) : T = 0 := by
  have split : d.weights.Split (inducedAct d.weights a) := by
    rw [← Induced.onPoints p.separates]
    exact d.split _
  let l : d.nabla b →ₗ[L] L := (LinearMap.proj (1:G.Point L)).comp (d.nabla b).subtype
  have hz (x : d.nabla a) : (T x).val 1 = 0 := by
    obtain ⟨s,v,hv,_,rfl⟩ := split x
    change l (T _) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hw : T (v j) ∈ d.weights.eig (inducedAct d.weights b) j := by
      intro t ht
      rw [← he,hv j t ht,map_smul]
    by_contra h
    have hj : j = b := section_at_identity hw h
    subst j
    have hx : v b ≠ 0 := fun h' => h (by rw [h',map_zero,map_zero])
    exact hn (section_at_identity (hv b) (evaluation p (hv b) hx hh)).symm
  ext x g
  have h := hz (inducedAct d.weights a g⁻¹ x)
  rw [he] at h
  change (T x).val (g⁻¹⁻¹ * 1) = 0 at h
  rw [inv_inv,mul_one] at h
  exact h

theorem geometric_scalar (p : d.SectionData) (T : d.nabla a →ₗ[L] d.nabla a)
    (he : ∀ g x, T (inducedAct d.weights a g x) = inducedAct d.weights a g (T x)) :
    ∃ c : L, T = c • LinearMap.id := by
  have split : d.weights.Split (inducedAct d.weights a) := by
    rw [← Induced.onPoints p.separates]
    exact d.split _
  let l : d.nabla a →ₗ[L] L := (LinearMap.proj (1:G.Point L)).comp (d.nabla a).subtype
  let E := fun b x => x ∈ d.weights.eig (inducedAct d.weights a) b
  have es (x : d.nabla a) : ∃ (s : Finset F.P) (v : F.P → d.nabla a),
      (∀ b, E b (v b)) ∧ (∀ b, E b (T (v b))) ∧ ∑ b ∈ s, v b = x := by
    obtain ⟨s,v,hv,_,h⟩ := split x
    refine ⟨s,v,hv,?_,h⟩
    intro j t ht
    rw [← he,hv j t ht,map_smul]
  have ker (x : d.nabla a) (hx : E a x) (h : l x = 0) : l (T x) = 0 := by
    have hz : x = 0 := Classical.byContradiction fun hn => evaluation p hx hn le_rfl h
    rw [hz,map_zero,map_zero]
  obtain ⟨c,hc⟩ := HeightCommutant.scalar_of_split T l E a es
    (fun _ _ hw => section_at_identity hw) ker
  refine ⟨c,?_⟩
  ext x g
  have h := hc (inducedAct d.weights a g⁻¹ x)
  rw [he] at h
  change (T x).val (g⁻¹⁻¹ * 1) = c * x.val (g⁻¹⁻¹ * 1) at h
  rw [inv_inv,mul_one] at h
  exact h

end
end PhaseTwo.InducedHom
