import QuotAtlasImage
import CharTwo.VertexOrbitOpenFinite

/-! The map from the ordinary closure to functions on its homogeneous
cover, in the release untwist. Its square relation, equivariance and
finiteness hold in the closure rings, without flatness on the boundary. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open CharTwo.Degree
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def ordinary (row : Y.OrbitRow z f F D) (s : G.Smooth) : B →ₐ[K] Untwist K C :=
  (row.squareRoot s).symm.toAlgHom.comp row.upper

theorem ordinary_injective (row : Y.OrbitRow z f F D) (s : G.Smooth) :
    Function.Injective (ordinary row s) :=
  (row.squareRoot s).symm.injective.comp row.upper_injective

theorem ordinary_at (row : Y.OrbitRow z f F D) (s : G.Smooth) (b : B) :
    Y.orbitRoot z f s (ordinary row s b) = Y.orbitAt z b :=
  congrArg Subtype.val ((row.squareRoot s).apply_symm_apply (row.upper b))

theorem ordinary_pull (row : Y.OrbitRow z f F D) (s : G.Smooth)
    (e : z = y.comp (Y.act u⁻¹)) :
    (Y.orbitRoot y f s).comp (ordinary row s) = Y.orbitAt y := by
  apply AlgHom.ext
  intro b
  have h := ordinary_at row s b
  rw [root_translate s e,orbitAt_translate e] at h
  have cancel (a : A) : G.rightPull u⁻¹ (G.rightPull u a) = a := by
    rw [←AlgHom.comp_apply,←G.rightPull_mul,inv_mul_cancel,G.rightPull_one]
    rfl
  exact (cancel _).symm.trans ((congrArg (G.rightPull u⁻¹) h).trans (cancel _))

theorem ordinary_equivariant (row : Y.OrbitRow z f F D) (s : G.Smooth)
    (Z : G.AlgebraAction C) (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f)) :
    Y.Equivariant (Z.untwist s hf) (ordinary row s) := by
  apply equivariant_iff.mpr
  refine (Representation.intertwines_points (G.separating_of_smooth s)
    Y.rep (Z.untwist s hf).rep (ordinary row s).toLinearMap).mpr ?_
  intro g b
  rw [act_rep,act_rep,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
  apply Y.orbitRoot_injective z f s row.bounds.detect
  rw [Y.orbitRoot_act z f s Z hf he,ordinary_at,ordinary_at,Y.orbitAt_act]

theorem ordinary_square (row : Y.OrbitRow z f F D) (s : G.Smooth) (b : B) :
    (f (Untwist.val (ordinary row s b))).val = b^2 :=
  row.middle_lower s b

theorem ordinary_squares (row : Y.OrbitRow z f F D) (s : G.Smooth) :
    Local.Squares (ordinary row s).toRingHom := by
  intro a
  obtain ⟨b,hb⟩ := row.upper_squares s (row.squareRoot s a)
  refine ⟨b,?_⟩
  change (row.squareRoot s).symm (row.upper b) = a^2
  rw [show row.upper b = _ from hb,map_pow,AlgEquiv.symm_apply_apply]

theorem ordinary_universal (row : Y.OrbitRow z f F D) (s : G.Smooth) :
    Local.UniversalHomeomorphism (ordinary row s).toRingHom := by
  let := row.domain
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective 2
  apply (ordinary_squares row s).universal (CharTwo.add_self_eq_zero _)
  rw [(RingHom.injective_iff_ker_eq_bot (ordinary row s).toRingHom).mp (ordinary_injective row s)]
  exact bot_le

theorem original_injective (row : Y.OrbitRow z f F D) (s : G.Smooth)
    (e : z = y.comp (Y.act u⁻¹)) :
    Function.Injective (Y.orbitAt y) := by
  rw [←ordinary_pull row s e]
  exact (root_injective s e row).comp (ordinary_injective row s)

variable [Algebra.FiniteType K B]

theorem ordinary_finite (row : Y.OrbitRow z f F D) (s : G.Smooth) :
    (ordinary row s).toRingHom.Finite :=
  (RingHom.Finite.of_surjective (row.squareRoot s).symm.toAlgHom.toRingHom
    (row.squareRoot s).symm.surjective).comp (row.finite_upper s)

theorem ordinary_degree (red : G.Reductive) (row : Y.OrbitRow z f F D) {n : ℕ}
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    letI := row.domain
    letI := source_domain red row
    degree (ordinary row red.smooth).toRingHom (ordinary_injective row red.smooth) = 2^n := by
  let := row.domain
  let := source_domain red row
  let := red.domain
  let := row.bounds.domain
  let v := (row.squareRoot red.smooth).symm
  have h := degree_comp row.upper.toRingHom row.upper_injective v.toRingEquiv.toRingHom v.injective
  rw [degree_bijective v.toRingEquiv.toRingHom v.injective v.surjective,mul_one] at h
  exact h.symm.trans (row.upper_degree red.smooth hr)

#print axioms ordinary_pull
#print axioms ordinary_equivariant
#print axioms ordinary_universal
#print axioms ordinary_degree

end
end QuotAtlas
