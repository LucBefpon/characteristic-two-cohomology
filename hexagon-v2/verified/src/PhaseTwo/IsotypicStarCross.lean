import PhaseTwo.IsotypicStarTransport
import PhaseTwo.CartanStarGround

/-! # Distinct labels give zero intertwiners across different geometric charts -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L A B : Type} [Field L] [Infinite L] [CommRing A] [Algebra L A]
    [CommRing B] [Algebra L B] {Y : AffineGroup L A} {Z : AffineGroup L B}
    {F : Y.Flag} {F' : Z.Flag} {d : F.Data} {d' : F'.Data}
    {a : F.P} {b : F'.P}

theorem aligned_zero (p : d.SectionData) {i : Y.Isomorphism Z} (c : i.Alignment F F')
    (hh : d.height a ≤ d'.height b) (hn : c.e b ≠ a) (T : d.nabla a →ₗ[L] d'.nabla b)
    (he : ∀ g x, T (inducedAct d.weights a g x) = inducedAct d'.weights b (i.hom.point g) (T x)) :
    T = 0 := by
  have split : d.weights.Split (inducedAct d.weights a) := by
    rw [← Induced.onPoints p.separates]
    exact d.split _
  let l : d'.nabla b →ₗ[L] L := (LinearMap.proj (1:Z.Point L)).comp (d'.nabla b).subtype
  have hz (x : d.nabla a) : (T x).val 1 = 0 := by
    obtain ⟨s,v,hv,_,rfl⟩ := split x
    change l (T _) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hw : T (v j) ∈ d'.weights.eig (inducedAct d'.weights b) (c.e.symm j) := by
      rintro _ ⟨t,rfl⟩
      have h (u) : inducedAct d.weights a (F.T.τ u) (v j) = (character j u : L) • v j := by
        have hv' := hv j (F.T.τ u) ⟨u,rfl⟩
        change _ = F.T.χ j (F.T.τ u) • v j at hv'
        rw [F.T.χ_apply] at hv'
        exact hv'
      change _ = F'.T.χ (c.e.symm j) (F'.T.τ t) • _
      rw [F'.T.χ_apply,c.push t,← he,h,map_smul,character_pull]
      rfl
    by_contra h
    have hj : j = c.e b := c.e.symm_apply_eq.mp (section_at_identity hw h)
    subst j
    have hx : v (c.e b) ≠ 0 := fun h' => h (by rw [h',map_zero,map_zero])
    exact hn (CartanStar.section_maximal p (hv _) hx (by rw [c.height d d']; exact hh))
  ext x g
  have h := hz (inducedAct d.weights a (i.inv.point g⁻¹) x)
  rw [he,i.hom_point] at h
  change (T x).val (g⁻¹⁻¹ * 1) = 0 at h
  rw [inv_inv,mul_one] at h
  exact h

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType L B]

theorem cross_zero (p : d.SectionData) (r : Z.Reductive) (i : Y.Isomorphism Z)
    (hh : d.height a ≤ d'.height b) (hn : i.pullWeights r F F' b ≠ a)
    (T : d.nabla a →ₗ[L] d'.nabla b)
    (he : ∀ g x, T (inducedAct d.weights a g x) = inducedAct d'.weights b (i.hom.point g) (T x)) :
    T = 0 := by
  let k := i.transporter r F F'
  let π := inducedAct d'.weights b
  let S := (π k⁻¹).comp T
  have hs : S = 0 := by
    apply aligned_zero p (i.matching r F F') hh hn
    intro g x
    change π k⁻¹ (T (inducedAct d.weights a g x)) = π ((i.adjusted r F F').hom.point g) (π k⁻¹ (T x))
    rw [he,i.adjusted_point]
    change π k⁻¹ (π _ _) = π (k⁻¹ * _ * k) (π k⁻¹ _)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,mul_inv_cancel_right]
  apply LinearMap.ext
  intro x
  have hv := congrArg (π k) (LinearMap.congr_fun hs x)
  change π k (π k⁻¹ (T x)) = π k 0 at hv
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,map_zero] at hv
  exact hv

end
end PhaseTwo.IsotypicStar
