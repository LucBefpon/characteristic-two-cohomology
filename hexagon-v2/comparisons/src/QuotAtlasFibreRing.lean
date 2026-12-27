import QuotAtlasFinite
import CharTwo.VertexOrbitOpenTruncated

/-! The actual finite fibre ring over y, even when the available row
is based at z = u·y. Its quotient presentation and augmentation use y. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {σ : B →ₐ[K] R} {j : R →ₐ[K] A} {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants}
    {F : G.Flag} {D n : ℕ}

theorem counit_point (h : j.comp σ = Y.orbitAt y) :
    (G.ε.comp j).comp σ = (Algebra.ofId K K).comp y := by
  rw [AlgHom.comp_assoc,h]
  exact AlgHom.ext (Y.orbit_counit y)

def augmentation (h : j.comp σ = Y.orbitAt y) : fiberRing σ y →ₐ[K] K :=
  ((fiberCartesian σ y).fiberPoints K).symm ⟨G.ε.comp j,counit_point h⟩

theorem augmentation_comp (h : j.comp σ = Y.orbitAt y) :
    (augmentation h).comp (fiberQuot σ y) = G.ε.comp j :=
  congrArg Subtype.val (((fiberCartesian σ y).fiberPoints K).apply_symm_apply
    ⟨G.ε.comp j,counit_point h⟩)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem root_counit_move (s : G.Smooth) (e : z = y.comp (Y.act u⁻¹))
    (Z : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) (a : Untwist K C) :
    (G.ε.comp (Y.orbitRoot y f s)) ((Z.untwist s hf).act u⁻¹ a) =
      G.ε (Y.orbitRoot z f s a) := by
  rw [←(Z.untwist s hf).orbitAt_eval,orbit_eq (root_equivariant s Z hf he),root_translate s e]
  have h := right_eval u (1 : G.Point K) (Y.orbitRoot y f s a)
  rw [one_mul] at h
  exact h.symm

variable [Algebra.FiniteType K B]

theorem fibre_model (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    let σ := ordinary row red.smooth
    let H := fiberRing σ y
    let ε := augmentation (ordinary_pull row red.smooth e)
    Module.Finite K H ∧ Module.finrank K H = 2 ^ n ∧
      ∃ v : Truncated.Model K n ≃ₐ[K] H, ε.comp v.toAlgHom = Truncated.origin K n := by
  intro σ H ε
  let := red.domain
  let := row.domain
  let := source_domain red row
  let X := Z.untwist red.smooth hf
  let b := (row.squareRoot red.smooth).symm
  let β := (fiberQuot σ y).comp ((X.act u⁻¹).comp b.toAlgHom)
  have ha : Function.Surjective (X.act u⁻¹) := by
    intro a
    refine ⟨X.act u a,?_⟩
    rw [←AlgHom.comp_apply,←X.act_mul,inv_mul_cancel,X.act_one]
    rfl
  have hs : Function.Surjective β :=
    (fiberQuot_surjective σ y).comp (ha.comp b.surjective)
  have hb (r : B) : β (row.upper r) = algebraMap K H (z r) := by
    change fiberQuot σ y (X.act u⁻¹ (σ r)) = _
    have eq : Y.Equivariant X σ := ordinary_equivariant row red.smooth Z hf he
    rw [eq.on_act,fiberQuot_apply,e]
    rfl
  have hc : ε.comp β = Y.coverPoint z := by
    apply AlgHom.ext
    intro a
    obtain ⟨w,rfl⟩ := (row.squareRoot red.smooth).surjective a
    change (ε.comp (fiberQuot σ y)) (X.act u⁻¹ ((row.squareRoot red.smooth).symm
      ((row.squareRoot red.smooth) w))) = G.ε (Y.orbitRoot z f red.smooth w)
    rw [AlgEquiv.symm_apply_apply,augmentation_comp]
    exact root_counit_move red.smooth e Z hf he w
  have hl := degree_le_fiber σ y (ordinary_finite row red.smooth) (ordinary_injective row red.smooth)
  rw [show Degree.degree σ.toRingHom _ = 2^n from ordinary_degree red row hr] at hl
  exact ⟨fiber_finite σ y (ordinary_finite row red.smooth),
    row.fiber_classify_of_lower red.smooth hr β ε hs hb hc hl⟩

#print axioms augmentation_comp
#print axioms root_counit_move
#print axioms fibre_model

end
end QuotAtlas
