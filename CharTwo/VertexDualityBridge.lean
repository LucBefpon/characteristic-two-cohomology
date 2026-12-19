import CharTwo.VertexDualityRepresentation
import CharTwo.VertexDualityFormDegree

/-!
# Comparing canonical modules in the two definitions

The source is the direct sum of the duals of local cohomology.  The
target is ordinary ambient Ext with top-form coefficient, expressed
via its free basis of top differentials.  Both directions have the
scheme-level equivariance, and the shift is recorded in each integer
degree. Ext in every other cohomological degree is zero.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P R : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R] [IsScalarTower K P R]
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (L : Internal U) (N : Internal W) (H : Over U W)
    {n D s : ℕ} {w : Omega W D D} (hw : Generates w)
    (Z : Generator U W n ((D : ℤ) - s))
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    (hd : G.separating) (h : Compatible X Y)
    (hX : Graded U X) (hY : Graded W Y)
    (h0 : ∀ x ∈ W.space 0, ∃ c : K, x = c • (1 : R))
    (hc : CharacterFree G) (hx : CentralTrivial X) (hy : CentralTrivial Y)
open AffineGroup
open scoped TensorProduct

def Bridge (U : IndexedAlgebra K P ℤ) (hY : Graded W Y) (h : Compatible X Y)
    {M : Type} [AddCommGroup M] [Module K M] (B : G.Representation M)
    (hd : G.separating) (D n s : ℕ) : Prop :=
  (∀ k, k ≠ n → Subsingleton (Ext K P R k)) ∧
  ∃ (L : Module R (sections W D)) (_ : IsScalarTower K R (sections W D))
    (_T : Module R (Ext K P R n)) (_ : IsScalarTower K R (Ext K P R n))
    (e : sections W D ≃ₗ[R] Ext K P R n)
    (Q : G.Representation (sections W D)) (V : G.Representation (Ext K P R n))
    (μ : R ⊗[K] Ext K P R n →ₗ[K] Ext K P R n),
      SectionMultiplication L ∧ (∀ (a : R) (z : Ext K P R n), a • z = mult a z) ∧
      (∀ j y, e y ∈ degree U W n (j-s) ↔ concentrated j y) ∧
      (∀ g y j, (Q.onPoints g y).val j = hY.omegaAction D j g (y.val j)) ∧
      (∀ g z, V.onPoints g z = LinearMap.det (B.onPoints g) • extAction h n g z) ∧
      Q.TestMap V (e.restrictScalars K).toLinearMap ∧
      V.TestMap Q (e.restrictScalars K).symm.toLinearMap ∧
      (∀ a z, μ (a ⊗ₜ[K] z) = mult a z) ∧
      (Y.rep.tensor V hd).TestMap V μ ∧
      ∃ y : sections W D, Generates (y.val D) ∧ concentrated D y ∧ Stage.Fixed Q y ∧ Stage.Fixed V (e y) ∧
        Function.Bijective (fun a : R => mult a (e y))

variable {M : Type} [AddCommGroup M] [Module K M] (B : G.Representation M)
    (hb : ∀ g, LinearMap.det (B.onPoints g) = 1) (hg : ∀ g, hY.omegaAction D D g w = w)

include L N H hw Z hX hY h0 hc hx hy hb hg in
theorem bridge : Bridge U hY h B hd D n s := by
  obtain ⟨V,hv,_⟩ := Z.rational L N H hd h hX hY h0 hc hx hy
  obtain ⟨Q,hq,hq',_⟩ := hw.section_representation N hY hg
  obtain ⟨ef,eb⟩ := comparison_test L N H hw Z hd h hX hY h0 hc hx hy V hv Q hq hg
  have he (g : G.Point K) (z : Ext K P R n) :
      V.onPoints g z = LinearMap.det (B.onPoints g) • extAction h n g z := by
    rw [hb,one_smul,hv]
  have ht := Stage.fixed_coact hq'
  refine ⟨Z.other,hw.sectionModule N,hw.section_tower N,Z.extModule,Z.tower,
    moduleComparison N hw Z,Q,V,Z.tensorMul,hw.section_multiplication N,
    Z.actual,comparison_degree L N H hw Z,hq,he,ef,eb,Z.tensorMul_apply,
    Z.tensorMul_test hd h V hv,hw.sectionsEquiv N 1,?_,(hw.section_generator N).2,
    ht,ht.map ef,?_⟩
  · rw [(hw.section_generator N).1]
    exact hw
  have he : (fun a : R => mult a (comparison N hw Z (hw.sectionsEquiv N 1))) = ⇑Z.linear := by
    funext a
    rw [comparison_apply,←Z.linear_mul,mul_one]
  change Function.Bijective (fun a : R => mult a (comparison N hw Z (hw.sectionsEquiv N 1)))
  rw [he]
  exact Z.linear.bijective

end
end CharTwo.Canonical.Ambient
