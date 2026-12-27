import PhaseTwo.OrbitFieldGradedLocalScope
import PhaseTwo.OrbitFieldGradedLocalAscend
import PhaseTwo.MultiplicityJets

/-! # A finite coefficient field for any homogeneous comparison -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

theorem tangent_finite (K : Type) [Field K] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) : Algebra.FiniteType K (Tangent m) := by
  let := Family.finite_adic K m
  exact Algebra.FiniteType.of_surjective _ (Family.special_surjective K (adic m))

variable {v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

def Realizes (D : IntermediateField K L)
    (v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n) : Prop :=
  ∃ u : D ⊗[K] Tangent m →ₐ[D] D ⊗[K] Tangent n, Comparison u ∧
    ∀ x, v (up K D L _ x) = up K D L _ (u x)

variable [Algebra.FiniteType K A]

theorem Comparison.finite [Algebra.IsAlgebraic K L] (h : Comparison v) :
    ∃ D : IntermediateField K L, FiniteDimensional K D ∧ Realizes D v := by
  let := tangent_finite K m
  obtain ⟨S,_,hs⟩ := scope_finite v ⊤ (fun _ => defined_top _)
  let D := IntermediateField.adjoin K (S : Set L)
  let hf : FiniteDimensional K D := IntermediateField.finiteDimensional_adjoin
    (fun c _ => Algebra.IsIntegral.isIntegral c)
  obtain ⟨u,hu⟩ := scope_top v D (hs D fun _ hc => IntermediateField.subset_adjoin K _ hc)
  exact ⟨D,hf,u,h.descend hu,hu⟩

theorem Comparison.galois_of_defined [Normal K L] (h : Comparison v)
    (hw : ∀ x, Defined (separableClosure K L) (v ((1:L) ⊗ₜ[K] x))) :
    ∃ D : IntermediateField K L, FiniteDimensional K D ∧ IsGalois K D ∧ Realizes D v := by
  let := tangent_finite K m
  obtain ⟨S,hS,hs⟩ := scope_finite v _ hw
  obtain ⟨D,hf,hg,hD⟩ := SplitField.finite_galois hS
  obtain ⟨u,hu⟩ := scope_top v D (hs D hD)
  exact ⟨D,hf,hg,u,h.descend hu,hu⟩

theorem Comparison.galois [Normal K L] [PerfectField K] (h : Comparison v) :
    ∃ D : IntermediateField K L, FiniteDimensional K D ∧ IsGalois K D ∧ Realizes D v := by
  apply h.galois_of_defined
  have he : separableClosure K L = ⊤ := by
    apply top_unique
    exact fun z _ => mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable K z)
  exact fun _ => he.symm ▸ defined_top _

end
end PhaseTwo.OrbitFieldGradedLocal
