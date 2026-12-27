import CharTwo.SymbolPGLOrder
import CharTwo.SymbolSLWeights

/-!
# Detecting the support of the grading on the comparison monoid

The implication from a weight to a nonzero cohomology piece uses
nonvanishing of actual induced sections and the height comparison.
The converse uses the nonzero class of uv.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable {K T : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing T] [Algebra K T] [Algebra.FiniteType K T] {G : AffineGroup K T}
    {F : G.Flag}

theorem nonzero_of_dominant (red : G.Reductive) (d : F.Data) (i : d.Λ)
    (q : ℕ) (hq : d.degree i.val = q) : G.Hq q ≠ ⊥ := by
  obtain ⟨r,h⟩ := root_structure K G red F d
  have hn := r.sections h red i
  obtain ⟨E⟩ := (CharTwo.theoremB K G red F d).cohomological.associated
  let B := E.split d.cartanDegreeGrading G.untwistGrading
  intro hz
  apply hn
  apply eq_bot_iff.mpr
  intro u hu
  let f : d.cartanFamily.space i := ⟨u,hu⟩
  have he : B.lift (d.cartanFamily.incl i f) ∈ Untwist.sub (G.Hq q) := by
    rw [← G.untwistGrading_nat,Vertex.Regular.Grading.mem_part]
    apply (B.graded _ _).mpr
    rw [←hq]
    exact d.incl_degree i f
  rw [hz,Untwist.mem_sub,Submodule.mem_bot] at he
  have h0 : B.lift (d.cartanFamily.incl i f) = 0 := he
  have h' := B.lift.injective (h0.trans (map_zero _).symm)
  have h'' := congrArg (d.cartanFamily.component i) h'
  rw [IndexedAlgebra.component_incl,map_zero] at h''
  exact (Submodule.mem_bot K).mpr (congrArg Subtype.val h'')

attribute [local instance] finite_type
variable (K)

theorem degree_two {F : (group K).Flag} (d : F.Data) :
    ∃ i : d.Λ, d.degree i.val = 2 := by
  let p : E K := ⟨_,UV K⟩
  let z := (cup K).symm p
  have he : (cup K z).val = U K * V K := congrArg Subtype.val ((cup K).apply_symm_apply p)
  have hx : z ∈ (group K).Hq 2 := by
    rw [cup_degree,he]
    exact (isHomogeneous_X K _).mul (isHomogeneous_X K _)
  have hn : z ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) he.symm
  exact SL2.dominant_of_degree (reductive K) d hx hn

theorem even_degree {F : (group K).Flag} (d : F.Data) (i : d.Λ) :
    Even (d.degree i.val).toNat := by
  apply Nat.not_odd_iff_even.mp
  intro h
  exact nonzero_of_dominant (reductive K) d i _
    (Int.toNat_of_nonneg (d.degree_nonneg i)).symm (cup_no_odd K h)

end
end CharTwo.PGL2
