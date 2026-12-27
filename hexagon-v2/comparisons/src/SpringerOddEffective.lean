import SpringerOddDatum

/-!
# Effective descent for the perfect cover

Recover the ground algebra from coefficients of the full transfer,
then check that the points with values in any proposed subalgebra are a
subgroup. Universal multiplication recovers the descended coproduct.
-/
noncomputable section
namespace SpringerOddEffective
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.CoverTwist _root_.PhaseTwo.CoverField
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 170000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {p : ℕ}
    {R D : Type} [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] [Algebra L D]
    [IsScalarTower K L D]

variable (d : Datum π) (sep : Y.separating)
    (hm : ∀ x y : Y.Point L, d.transfer (x*y) = d.transfer x * d.transfer y)

section
variable [IsAlgClosed L] [IsDomain B] (hπ : CentralIsogeny π)
    (hp : _root_.commutator (Y.Point L) = ⊤)
include hπ

theorem unit_law (b : B) : specialize (AlgEquiv.refl : L ≃ₐ[K] L) B (d.δ b) = b := by
  rw [d.eval]
  refine (SpringerOddInterpolation.agree hπ _ (RingHom.id _) ?_ (fun _ => rfl) b).symm
  intro z
  rw [RingHom.id_apply]
  apply congrArg π.pull
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,←hx,←hy]
  | tmul l a => rfl

include sep hm hp

theorem extends_fixed : Scalar.Extends K L d.fixed.val.toRingHom := by
  apply Scalar.Extends.recognize _ _ d.independent
  · intro c
    exact (d.fixed.val.commutes c).trans (IsScalarTower.algebraMap_apply K L B c)
  intro b
  obtain ⟨s,hs⟩ := Scalar.tensor_sum K L (d.δ b)
  have he := congrArg (specialize (AlgEquiv.refl : L ≃ₐ[K] L) B) hs
  rw [map_sum,unit_law d hπ] at he
  rw [← he]
  apply Submodule.sum_mem
  intro k _
  let u := (Scalar.basis K L).coord k
  have h := congrArg (slice u) (SpringerOddDatum.cocycle d sep hm hπ hp b)
  rw [slice_tensorMap,slice_tensorMap] at h
  have hx : slice u (d.δ b) ∈ d.fixed := h
  rw [specialize_tmul,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,hx⟩,rfl⟩)
end

include sep hm

theorem subgroup (ext : Scalar.Extends K L d.fixed.val.toRingHom) (i : R →ₐ[K] D) :
    ∃ S : Subgroup (Y.Point D), ∀ x, x ∈ S ↔ ∀ b : d.fixed, x.eval (d.fixed.val b) ∈ i.range := by
  let S := (pointSubgroup Y (tensorMap L i).range).comap (SpringerOddDatum.hom d sep hm)
  refine ⟨S,fun x => ?_⟩
  change (∀ b, (d.transfer x).eval b ∈ (tensorMap L i).range) ↔ _
  constructor
  · intro h b
    have he := h (d.fixed.val b)
    rwa [d.transfer_fixed,tensor_range] at he
  intro h b
  obtain ⟨s,he⟩ := ext.expand b
  have hv : ∑ k ∈ s, Scalar.basis K L k • d.fixed.val (ext.part ((Scalar.basis K L).coord k) b) = b := he
  rw [←hv,map_sum]
  apply Subalgebra.sum_mem
  intro k _
  rw [map_smul,d.transfer_fixed]
  exact Subalgebra.smul_mem _ ((tensor_range _ _).mpr (h _)) _

theorem hopf (ext : Scalar.Extends K L d.fixed.val.toRingHom) : CoverHopf.Data π d.fixed.val := by
  refine ⟨ext,fun a => ⟨⟨_,d.base a⟩,rfl⟩,?_,?_,?_⟩
  · obtain ⟨S,hS⟩ := subgroup d sep hm ext (Algebra.ofId K L)
    intro r
    have h := (hS 1).mp S.one_mem r
    rw [Point.one_eval,Algebra.algebraMap_self_apply] at h
    exact h
  · obtain ⟨S,hS⟩ := subgroup d sep hm ext d.fixed.val
    have h : Y.generic ∈ S := (hS _).mpr fun r => ⟨r,rfl⟩
    exact (hS _).mp (S.inv_mem h)
  let j := CoverHopf.tensor (L := L) d.fixed.val
  let x : Y.Point (B ⊗[L] B) := ⟨includeLeft⟩
  let y : Y.Point (B ⊗[L] B) := ⟨includeRight⟩
  obtain ⟨S,hS⟩ := subgroup d sep hm ext j
  have hx : x ∈ S := (hS _).mpr fun r => ⟨r ⊗ₜ[K] 1,by
    change j _ = d.fixed.val r ⊗ₜ[L] (1 : B)
    unfold j; rw [CoverHopf.tensor_tmul,map_one]⟩
  have hy : y ∈ S := (hS _).mpr fun r => ⟨1 ⊗ₜ[K] r,by
    change j _ = (1 : B) ⊗ₜ[L] d.fixed.val r
    unfold j; rw [CoverHopf.tensor_tmul,map_one]⟩
  have hg := (hS _).mp (S.mul_mem hx hy)
  have hid : productMap x.eval y.eval = AlgHom.id L (B ⊗[L] B) := by
    apply Algebra.TensorProduct.ext'
    intro r s
    rw [productMap_apply_tmul]
    change (r ⊗ₜ[L] (1 : B)) * ((1 : B) ⊗ₜ[L] s) = r ⊗ₜ[L] s
    rw [tmul_mul_tmul,mul_one,one_mul]
  intro b
  specialize hg b
  rwa [Point.mul_eval,hid,AlgHom.id_apply] at hg

omit sep hm [Algebra K B] [IsScalarTower K L B] in
theorem descend [Normal K L] [IsAlgClosed L] [Algebra.FiniteType K A] [Algebra.FiniteType L B]
    [Fact p.Prime] [CharP L p] (ho : p ≠ 2) (rad : Radical p (H.extendField L))
    (hπ : SchemeCover π) (hp : _root_.commutator (Y.Point L) = ⊤) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
      (X : AffineGroup K R) (q : X.Hom H), ∃ e : Y.Isomorphism (X.extendField L),
        (q.scalarExtension L).comp e.hom = π := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let hy : SmoothConnected Y := ⟨hπ.reductive.smooth,hπ.reductive.connected⟩
  let := hy.domain p
  obtain ⟨d,hm⟩ := SpringerOddDatum.datum ho rad hπ hp
  have e := extends_fixed d Y.separating_of_reduced hm hπ.isogeny hp
  have h := hopf d Y.separating_of_reduced hm e
  exact ⟨d.fixed,inferInstance,inferInstance,CoverHopf.finite_type h.extends_,h.descend⟩

#print axioms extends_fixed
#print axioms hopf
#print axioms descend
end SpringerOddEffective
