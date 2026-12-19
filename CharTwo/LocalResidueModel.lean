import CharTwo.LocalResidualTransport

/-!
# Presenting the residual restricted law by representatives

A linear family of representatives in the centralizer induces a
linear map to its actual quotient, with kernel and surjectivity read
off in the ambient Lie algebra. Compatibility with restricted squares
can be checked modulo the image on any chosen representatives.
-/

namespace CharTwo.Local.Operator
noncomputable section
set_option autoImplicit false
variable {K W V : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (T : Operator K V) (u : W →ₗ[K] V) (hu : u.range ≤ T.kernel)

def represent : W →ₗ[K] T.Residue :=
  T.inside.mkQ.comp (u.codRestrict T.kernel fun w => hu ⟨w,rfl⟩)

theorem represent_apply (w : W) :
    T.represent u hu w = T.inside.mkQ ⟨u w,hu ⟨w,rfl⟩⟩ := rfl

theorem represent_zero (w : W) : T.represent u hu w = 0 ↔ u w ∈ T.image :=
  T.mk_zero _

theorem represent_onto (h : T.kernel ≤ T.image ⊔ u.range) :
    Function.Surjective (T.represent u hu) := by
  intro q
  obtain ⟨v,rfl⟩ := T.inside.mkQ_surjective q
  obtain ⟨b,hb,y,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (h v.property)
  refine ⟨w,Eq.symm (sub_eq_zero.mp ?_)⟩
  rw [represent_apply,← map_sub,T.mk_zero]
  change v.val - u w ∈ T.image
  rw [← he,add_sub_cancel_right]
  exact hb

theorem represent_inj (h : ∀ w, u w ∈ T.image → w = 0) :
    Function.Injective (T.represent u hu) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun w hw => h _ ((T.represent_zero u hu w).mp hw))

end
end CharTwo.Local.Operator

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Local
variable {K A W V J : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] {P : Law K W J} {x : G.lie} {hx : G.rsq x = 0}
    {M : Submodule K G.lie}

/-- Identification of a lower-rank restricted law with an actual
subspace in the distribution Lie algebra. -/
structure SubspaceModel (G : AffineGroup K A) (P : Law K W J) (M : Submodule K G.lie) where
  incl : W →ₗ[K] G.lie
  inj : Function.Injective incl
  space : incl.range = M
  square : ∀ w, G.rsq (incl w) = incl (P.sq w)

namespace SubspaceModel
variable (f : G.SubspaceModel P M)

omit [Algebra.FiniteType K A] in
theorem mem (w : W) : f.incl w ∈ M := f.space.le ⟨w,rfl⟩

omit [Algebra.FiniteType K A] in
theorem obtain_mem {v : G.lie} (hv : v ∈ M) : ∃ w : W, f.incl w = v := by
  rw [← f.space] at hv
  exact hv

theorem toral (z : W) (hz : G.rsq (f.incl z) = f.incl z)
    (hc : M ≤ LinearMap.ker (G.model.ad (f.incl z))) : P.Toral z := by
  intro c w
  apply f.inj
  have hh := LinearMap.mem_ker.mp (hc (f.mem w))
  rw [← f.square,map_add,map_smul,← G.model_rsq,G.model.squareMap_add,G.model.squareMap_smul,
    G.model.ad_symm,map_smul,G.model.ad_symm,hh,smul_zero,add_zero,G.model_rsq,G.model_rsq,
    hz,f.square,map_add,map_smul]

end SubspaceModel

theorem residual_scaled (s : G.Smooth) (u : W →ₗ[K] G.lie)
    (hu : u.range ≤ (G.centralizerOperator x hx).kernel)
    (h : ∀ w, G.rsq (u w) - u (P.sq w) ∈ (G.centralizerOperator x hx).image) :
    P.Scaled (G.residualLaw x hx s) ((G.centralizerOperator x hx).represent u hu) 1 := by
  intro w
  rw [one_smul,Operator.represent_apply,residual_square,Operator.represent_apply,← sub_eq_zero,
    ← map_sub,Operator.mk_zero]
  exact h w

theorem residual_zero_extension (s : G.Smooth) (u : (V × W) →ₗ[K] G.lie)
    (hu : u.range ≤ (G.centralizerOperator x hx).kernel)
    (hb : Function.Bijective ((G.centralizerOperator x hx).represent u hu))
    (h : ∀ (v : V) (w : W), G.rsq (u (v,w)) - u (0,P.sq w) ∈ (G.centralizerOperator x hx).image) :
    (G.residualLaw x hx s).ZeroExtension P (LinearEquiv.ofBijective _ hb) := by
  intro v w
  change (G.residualLaw x hx s).sq ((G.centralizerOperator x hx).represent u hu (v,w)) =
    (G.centralizerOperator x hx).represent u hu (0,P.sq w)
  rw [Operator.represent_apply,residual_square,Operator.represent_apply,← sub_eq_zero,
    ← map_sub,Operator.mk_zero]
  exact h v w

end
end CharTwo.AffineGroup
