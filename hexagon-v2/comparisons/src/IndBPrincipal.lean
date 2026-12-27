import IndBSheaf
import CharTwo.VertexOrbitOpenFlatCover
import Mathlib.RingTheory.AdjoinRoot

/-!
Principal open covers as finite affine fppf families. No finite type or
reducedness hypothesis on the test ring is needed.
-/
noncomputable section
namespace IndB.Principal
open CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

open Polynomial in
/-- Present the principal localization by one inverse, as in mathlib's
Localization/Away/AdjoinRoot (outside the checked import closure). -/
theorem fp_away (x : R) : Algebra.FinitePresentation R (Localization.Away x) := by
  let p := C x * X - 1
  let u : AdjoinRoot p →ₐ[R] Localization.Away x :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R _) (IsLocalization.Away.invSelf x)
      (by simp [p,IsLocalization.Away.mul_invSelf])
  have h : IsUnit (Algebra.ofId R (AdjoinRoot p) x) :=
    .of_mul_eq_one _ (AdjoinRoot.root_isInv x)
  let v : Localization.Away x →ₐ[R] AdjoinRoot p := IsLocalization.Away.liftAlgHom x h
  have e : AdjoinRoot p ≃ₐ[R] Localization.Away x :=
    AlgEquiv.ofAlgHom u v
      (Subsingleton.elim (h := IsLocalization.algHom_subsingleton (Submonoid.powers x)) _ _)
      (Subsingleton.elim (h := AdjoinRoot.algHom_subsingleton) _ _)
  exact Algebra.FinitePresentation.equiv e

private def Presented (R : Type) [CommRing R] (ι : Type) : Prop :=
  ∀ (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FinitePresentation R (A i)], Algebra.FinitePresentation R (∀ i, A i)

theorem fp_pi (R : Type) [CommRing R] (ι : Type) [Finite ι] : Presented R ι := by
  refine Finite.induction_empty_option (P := Presented R) ?_ ?_ ?_ ι
  · intro α β e h A _ _ _
    have := h (fun i => A (e i))
    exact Algebra.FinitePresentation.equiv (AlgEquiv.piCongrLeft R A e)
  · intro A _ _ _
    let f := Algebra.ofId R (∀ i, A i)
    refine Algebra.FinitePresentation.of_surjective (f := f)
      (fun _ => ⟨0,Subsingleton.elim _ _⟩) ?_
    have he : RingHom.ker f.toRingHom = ⊤ :=
      top_unique fun x _ => (show f x = 0 from Subsingleton.elim _ _)
    rw [he]
    exact Ideal.fg_top _
  · intro α _ h A _ _ _
    let B : α → Type := fun i => A (some i)
    let e : (∀ i, A i) ≃ₐ[R] A none × (∀ i, B i) :=
      { RingEquiv.piOptionEquivProd with commutes' := fun _ => rfl }
    have := h B
    have := Disjoint.fp_pair R (A none) (∀ i, B i)
    exact Algebra.FinitePresentation.equiv e.symm

theorem flat_pi [Finite ι] (h : ∀ i, Flat R (A i)) : Flat R (∀ i, A i) := by
  classical
  let := Fintype.ofFinite ι
  intro M N _ _ _ _ f hf x y he
  let u (i : ι) : (∀ i, A i) →ₗ[R] A i := LinearMap.proj i
  let v (i : ι) : A i →ₗ[R] (∀ i, A i) := LinearMap.single R A i
  have rep (z : (∀ i, A i) ⊗[R] M) :
      ∑ i, (v i).rTensor M ((u i).rTensor M z) = z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]
    | tmul p m =>
      simp only [LinearMap.rTensor_tmul,←TensorProduct.sum_tmul]
      have e : ∑ i, v i (u i p) = p := by
        funext j
        rw [Finset.sum_apply,Finset.sum_eq_single j]
        · simp [v,u]
        · intro i _ hij
          simp [v,Pi.single_eq_of_ne (Ne.symm hij)]
        · exact fun h => False.elim (h (Finset.mem_univ _))
      rw [e]
  refine (rep x).symm.trans (Eq.trans ?_ (rep y))
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((v i).rTensor M)
  apply h i f hf
  have a := congrArg ((u i).rTensor N) he
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,LinearMap.rTensor_comp_lTensor] at a
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,LinearMap.lTensor_comp_rTensor,a]

def loc (K : Type) [Field K] [Algebra K R] (x : R) : R →ₐ[K] Localization.Away x :=
  IsScalarTower.toAlgHom K R _

theorem fppf [Finite ι] (x : ι → R) (hx : Ideal.span (Set.range x) = ⊤) :
    IndB.Fppf (AlgHom.pi fun i => loc K (x i)) := by
  let B := fun i => Localization.Away (x i)
  apply (cover_iff _).mp
  change CharTwo.OrbitOpen.Fppf (algebraMap R (∀ i, B i))
  constructor
  · apply faithfullyFlat_algebraMap.mpr
    refine ⟨flat_pi (A := B) (fun i => flat_localization (Submonoid.powers (x i))),?_⟩
    intro M _ _
    apply (injective_iff_map_eq_zero _).mpr
    intro m hm
    have c : Covers (AlgHom.id K R) (Set.range x) := by simpa [Covers] using hx
    apply c.vanish m
    rintro _ ⟨i,rfl⟩
    have e := congrArg ((LinearMap.proj (R := R) (φ := B) i).rTensor M) hm
    rw [TensorProduct.mk_apply,LinearMap.rTensor_tmul,map_zero] at e
    exact local_zero (S := B i) (s := x i) e
  · have : ∀ i, Algebra.FinitePresentation R (B i) := fun i => fp_away (x i)
    exact RingHom.finitePresentation_algebraMap.mpr (fp_pi R ι B)

variable [Finite ι] {P : Presentation K} (H : Sheaf P)
  {x : ι → R} (hx : Ideal.span (Set.range x) = ⊤)

include H hx in
theorem ext {p q : P.Space R} (e : ∀ i, p.res (loc K (x i)) = q.res (loc K (x i))) :
    p = q := by
  have h := H (fun i => Localization.Away (x i)) _ (fppf x hx)
    (fun i => q.res (loc K (x i))) (by
      intro V _ _ i j u v huv
      rw [Presentation.Space.res_comp,Presentation.Space.res_comp,huv])
  exact h.unique e (fun _ => rfl)

theorem factor (f : R →ₐ[K] S) (r : R) :
    ∃ v : Localization.Away r →ₐ[K] Localization.Away (f r),
      v.comp (loc K r) = (loc K (f r)).comp f := by
  let g := (loc K (f r)).comp f
  have h : IsUnit (g r) := IsLocalization.Away.algebraMap_isUnit (f r)
  refine ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away r) (f := g) r h, ?_⟩
  apply AlgHom.ext
  intro a
  exact IsLocalization.Away.lift_eq (S := Localization.Away r) (g := g.toRingHom) r h a

include H hx in
theorem ext_map (f : R →ₐ[K] S) {p q : P.Space S}
    (e : ∀ i (v : Localization.Away (x i) →ₐ[K] Localization.Away (f (x i))),
      v.comp (loc K (x i)) = (loc K (f (x i))).comp f →
        p.res (loc K (f (x i))) = q.res (loc K (f (x i)))) : p = q := by
  have h : Ideal.span (Set.range (f ∘ x)) = ⊤ := by
    rw [Set.range_comp,←Ideal.map_span,hx,Ideal.map_top]
  apply ext H h
  intro i
  obtain ⟨v,hv⟩ := factor f (x i)
  exact e i v hv

#print axioms fppf
#print axioms ext_map
end IndB.Principal
