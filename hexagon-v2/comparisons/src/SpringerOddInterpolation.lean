import SpringerOddUnique
import PhaseTwo.CoverRegularDatum

/-!
# Interpolating the semilinear lifts

Rigidity at the identity compares two lifts on a finite presentation.
No étaleness is required of the kernel. The resulting functions on
the reduced double tensor product assemble into a regular homomorphism.
-/
noncomputable section
namespace SpringerOddInterpolation
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.CoverTwist _root_.PhaseTwo.CoverField
open _root_.PhaseTwo.RegularLift _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 130000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

variable [IsAlgClosed L] [IsDomain B]

theorem agree (hπ : CentralIsogeny π) (t : Lift π σ) (u : B →+* B)
    (hb : ∀ z, u (π.pull z) = π.pull (coefficients σ A z))
    (he : ∀ b, Y.ε (u b) = σ (Y.ε b)) (b : B) : u b = t.auto b := by
  let w := t.auto.symm.toAlgHom.toRingHom.comp u
  have hw (z) : w (π.pull z) = π.pull z := by
    change t.auto.symm (u (π.pull z)) = _
    rw [hb,←transform t,t.auto.symm_apply_apply]
  let x : Y.Point B := ⟨{ w with
    commutes' := fun l => by rw [←π.pull.commutes l]; exact hw _ }⟩
  have h : π.point x = π.point Y.generic := Point.ext (AlgHom.ext hw)
  have hx : Point.extend Y.ε x = Point.extend Y.ε Y.generic := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change Y.ε (t.auto.symm (u c)) = Y.ε c
    apply σ.injective
    rw [←t.counit,t.auto.apply_symm_apply,he]
  exact t.auto.symm_apply_eq.mp (congrArg (fun z : Y.Point B => z.eval b)
    (Rep.finite_lift_unique hπ h Y.ε hx))

variable [Normal K L] [IsScalarTower K L B] [Algebra.FiniteType K A]
  [Algebra.FiniteType L B]

open MvPolynomial in
theorem interpolate (hπ : CentralIsogeny π)
    (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) (b : B) :
    ∃ z : L ⊗[K] B, ∀ σ, specialize σ B z = (t σ).auto b := by
  let := π.pull.toRingHom.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] A)
  let : IsScalarTower L (L ⊗[K] A) B :=
    IsScalarTower.of_algebraMap_eq fun l => (π.pull.commutes l).symm
  let : Algebra.FinitePresentation (L ⊗[K] A) B := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType L (L ⊗[K] A) B)
  obtain ⟨n,f,hf,hg⟩ := Algebra.FinitePresentation.out (R := L ⊗[K] A) (A := B)
  obtain ⟨q,rfl⟩ := hf b
  have hx : Near fun σ : L ≃ₐ[K] L => ∀ i : Fin n, σ (Y.ε (f (X i))) = Y.ε (f (X i)) :=
    ⟨Set.range (fun i => Y.ε (f (X i))),Set.finite_range _,fun σ h i => h _ ⟨i,rfl⟩⟩
  obtain ⟨s,hs,h⟩ := ((near_relations f hg).both (near_eval f q)).both hx
  apply CoverField.interpolate (fun σ => (t σ).auto (f q)) s hs
  intro σ τ e
  let r := σ.trans τ.symm
  obtain ⟨⟨hr,hq⟩,hm⟩ := h r fun c hc =>
    (congrArg τ.symm (e c hc)).trans (τ.symm_apply_apply c)
  let w := RingHom.liftOfSurjective f.toRingHom hf ⟨reevaluate r f,hr⟩
  have hw (a) : w (f a) = reevaluate r f a :=
    RingHom.liftOfSurjective_comp_apply f.toRingHom hf ⟨reevaluate r f,hr⟩ a
  let u := (t τ).auto.toAlgHom.toRingHom.comp w
  have hc (z) : f (C z) = π.pull z := f.commutes z
  have hb (z) : u (π.pull z) = π.pull (coefficients σ A z) := by
    change (t τ).auto (w (π.pull z)) = _
    rw [←hc,hw,reevaluate_C]
    change (t τ).auto (π.pull _) = _
    rw [transform]
    apply congrArg π.pull
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul c a =>
      rw [coefficients_apply,coefficients_apply,coefficients_apply]
      exact congrArg (fun z => z ⊗ₜ[K] a) (τ.apply_symm_apply (σ c))
  have hε := match_counit (t σ) u hb f.toRingHom hf hc (by
    intro i
    change Y.ε ((t τ).auto (w (f (X i)))) = σ (Y.ε (f (X i)))
    rw [hw,reevaluate_X,(t τ).counit]
    exact (congrArg τ (hm i).symm).trans (τ.apply_symm_apply _))
  rw [←agree hπ (t σ) u hb hε]
  change (t τ).auto (w (f q)) = _
  rw [hw,hq]

theorem family (hπ : CentralIsogeny π) (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) :
    ∃ f : Y.Point L →* Y.Point (DoubleReduction K L),
      Family (points Y) ((reduceDouble K L).toRingHom.comp (rightScalar K L)) f ∧
      (∀ x, π.point (f x) = Point.extend (reduceDouble K L) (baseFamily π x)) ∧
      ∀ σ x, Point.extend (residue σ) (f x) = (t σ).points.symm x := by
  choose z hz using interpolate hπ t
  let v (b : B) (x : Y.Point L) := reduceDouble K L (sample K x (z b))
  have he (b) (σ) (x) : residue σ (v b x) = ((t σ).points.symm x).eval b := by
    unfold v
    rw [residue_sample,hz]
    apply σ.injective
    rw [σ.apply_symm_apply,← (t σ).eval,(t σ).points.apply_symm_apply]
  let a (x : Y.Point L) : B →ₐ[L] DoubleReduction K L := {
    toFun b := v b x
    map_zero' := residue_ext (fun σ => by rw [he,map_zero,map_zero])
    map_one' := residue_ext (fun σ => by rw [he,map_one,map_one])
    map_add' b c := residue_ext (fun σ => by rw [he,map_add,map_add,he,he])
    map_mul' b c := residue_ext (fun σ => by rw [he,map_mul,map_mul,he,he])
    commutes' l := residue_ext (fun σ => by rw [he,AlgHom.commutes,AlgHom.commutes]) }
  let u : Y.Point L → Y.Point (DoubleReduction K L) := fun x => ⟨a x⟩
  have hu (σ) (x) : Point.extend (residue σ) (u x) = (t σ).points.symm x :=
    Point.ext (AlgHom.ext fun b => he b σ x)
  let f : Y.Point L →* Y.Point (DoubleReduction K L) := {
    toFun := u
    map_one' := residue_point_ext fun σ => by rw [hu,map_one,map_one]
    map_mul' x y := residue_point_ext fun σ => by rw [hu,map_mul,map_mul,hu,hu] }
  refine ⟨f,fun b => post (sample_mem Y (z b)) (reduceDouble K L).toRingHom,
    fun x => residue_point_ext fun σ => ?_,hu⟩
  change π.point (Point.extend (residue σ) (u x)) = _
  rw [hu,baseFamily_residue (t σ)]

#print axioms agree
#print axioms interpolate
#print axioms family
end SpringerOddInterpolation
