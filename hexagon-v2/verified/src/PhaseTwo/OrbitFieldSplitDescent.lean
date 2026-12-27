import PhaseTwo.OrbitFieldSplitData
import PhaseTwo.CCommon
import CharTwo.ScalarDescent

/-! # Descent by taking one coefficient of a geometric Frobenius splitting -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}
variable {R D : Type} [CommRing R] [Algebra K R] [CommRing D] [Algebra L D]
    {i : R →+* D}

/-- Transport of an additive operator between two presentations of an algebra. -/
def via {P : Type} [CommRing P] [Algebra K P] (e : R ≃ₐ[K] P) (U : R →+ R) : P →+ P :=
  e.toRingEquiv.toAddEquiv.toAddMonoidHom.comp
    (U.comp e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom)

theorem via_apply {P : Type} [CommRing P] [Algebra K P] (e : R ≃ₐ[K] P)
    (U : R →+ R) (x : R) : via e U (e x) = e (U x) := by
  change e (U (e.symm (e x))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Choose any linear functional on L taking 1 to 1. No separable
trace, square roots in K or equivariance of this functional are required. -/
def descend (h : Scalar.Extends K L i) (u : L →ₗ[K] K) (U : D →+ D) : R →+ R :=
  (h.part u).comp (U.comp i.toAddMonoidHom)

theorem descend_one (h : Scalar.Extends K L i) {u : L →ₗ[K] K} (hu : u 1 = 1)
    {U : D →+ D} (hU : U 1 = 1) : descend h u U 1 = 1 := by
  change h.part u (U (i 1)) = _
  rw [map_one,hU,← map_one i,h.part_apply,hu,one_smul]

theorem descend_linear (h : Scalar.Extends K L i) (u : L →ₗ[K] K)
    {U : D →+ D} (hU : ∀ x y, U (x^2*y) = x*U y) (x y : R) :
    descend h u U (x^2*y) = x * descend h u U y := by
  change h.part u (U (i (x^2*y))) = x * h.part u (U (i y))
  rw [map_mul,map_pow,hU,mul_comm (i x),h.part_mul,mul_comm]

/-- The splitting on R simultaneously descends through every evaluation
compatible with the geometric operator. -/
theorem of_coefficient (h : Scalar.Extends K L i) {u : L →ₗ[K] K} (hu : u 1 = 1)
    (w : Scalar.Extends K L j) (hw : FieldTest.Compatible w X Y)
    (hr : IsReduced (L ⊗[K] A)) (e : R ≃ₐ[K] X.lieInvariants)
    (f : D ≃ₐ[L] Y.lieInvariants) (he : ∀ x, (f (i x)).val = j (e x).val)
    {U : D →+ D} {T : ↥Y.lieInvariants →+ ↥Y.lieInvariants}
    (hT : RestrictionSplitting Y T) (hU : ∀ x : D, T (f x) = f (U x)) :
    Simultaneous X j Y (via e (descend h u U)) := by
  refine ⟨w,hw,hr,?_,?_,?_⟩
  · have ho : U 1 = 1 := by
      apply f.injective
      rw [← hU,map_one,hT.one]
    simpa only [map_one,descend_one h hu ho] using via_apply e (descend h u U) 1
  · have hl (x y : D) : U (x^2*y) = x * U y := by
      apply f.injective
      rw [← hU,map_mul,map_pow,hT.linear,hU,map_mul]
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← map_pow,← map_mul,via_apply,via_apply,descend_linear h u hl,map_mul]
  intro I hi hs x hx
  obtain ⟨x,rfl⟩ := e.surjective x
  have hm : (f (U (i x))).val ∈ I.map j := by
    rw [← hU]
    exact hT.preserves _ hi hs _ (by rw [he]; exact Ideal.mem_map_of_mem _ hx)
  rw [via_apply]
  have eq : w.part u (f (U (i x))).val = (e (descend h u U x)).val :=
    h.part_natural w (X.lieInvariants.val.comp e.toAlgHom)
      (Y.lieInvariants.val.comp f.toAlgHom) he u (U (i x))
  rw [← eq]
  exact w.part_mem u hm
end
end PhaseTwo.OrbitFieldSplit
