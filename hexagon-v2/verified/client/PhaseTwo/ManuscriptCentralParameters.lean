import PhaseTwo.ManuscriptCentralJacobian

/-!
# Independent linear parts of the defining equations
-/
namespace PhaseTwo.ManuscriptCentral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

/-- A conjugation-stable splitting of the cotangent space at the identity. -/
structure Parameters (G : AffineGroup K A) where
  V : Submodule K A
  centered : ∀ a ∈ V, G.ε a = 0
  stable : ∀ (g : G.Point K) (a : A), a ∈ V → G.conjugation.act g a ∈ V
  basis : Function.Bijective (G.jetCovector.comp V.subtype)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem smooth_of_equations (s : G.Smooth) (U : G.SubgroupEquations) (E : Submodule K A)
    (he : ∀ a ∈ E, a ∈ U.ideal) (hi : Function.Injective (G.jetCovector.comp E.subtype))
    (hl : U.ideal ≤ Ideal.span (E : Set A) ⊔ G.m * U.ideal) : U.scheme.Smooth := by
  let := G.finite_lie
  let j := G.jetCovector.comp E.subtype
  let := Module.Finite.of_injective j hi
  let b := Module.finBasis K E
  let f := fun i => (b i).val
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let v := fun i => (Module.evalEquiv K G.lie).symm ((b.coord i).comp p)
  intro R S _ _ _ _ q
  refine jacobian s U f v (fun i => he _ (b i).property) ?_ (hl.trans (sup_le_sup_right ?_ _)) q
  · intro i k
    change Module.evalEquiv K G.lie (v k) (j (b i)) = _
    rw [show v k = _ from rfl,LinearEquiv.apply_symm_apply,LinearMap.comp_apply,
      show p (j (b i)) = b i from LinearMap.congr_fun hp (b i)]
    simp [Module.Basis.coord_apply,Finsupp.single_apply]
  apply Ideal.span_le.mpr
  intro a ha
  let z : E := ⟨a,ha⟩
  have h : ∑ i, b.repr z i • f i = a := by
    have hs := congrArg E.subtype (b.sum_repr z)
    rw [map_sum] at hs
    simp only [map_smul] at hs
    exact hs
  rw [← h]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

end
end PhaseTwo.ManuscriptCentral
