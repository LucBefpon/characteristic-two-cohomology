import PhaseTwo.CoverUniversalFieldTransfer

/-!
# Recovering a morphism from its descended coordinates
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

theorem field_hom_injective (L : Type) [Field L] [Algebra K L] :
    Function.Injective (fun f : Y.Hom Z => f.scalarExtension L) := by
  intro f g he
  apply Hom.ext
  apply AlgHom.ext
  intro c
  apply Rep.extension_injective (K := K) L B
  change 1 ⊗ₜ[K] f.pull c = 1 ⊗ₜ[K] g.pull c
  rw [← f.scalarExtension_pull,← g.scalarExtension_pull]
  exact congrArg (fun v => v.pull (1 ⊗ₜ[K] c)) he

theorem field_comp (L : Type) [Field L] [Algebra K L] (f : Y.Hom Z) (ρ : Z.Hom H) :
    (ρ.comp f).scalarExtension L = (ρ.scalarExtension L).comp (f.scalarExtension L) := by
  apply Hom.ext
  apply Scalar.ext L
  intro a
  rw [Hom.scalarExtension_pull,Hom.comp_pull,Hom.comp_pull,Hom.scalarExtension_pull,
    Hom.scalarExtension_pull]

theorem coordinate_product {f : (Y.extendField L).Hom (Z.extendField L)}
    (p : C →ₐ[K] B) (h : ∀ c, 1 ⊗ₜ[K] p c = f.pull (1 ⊗ₜ[K] c))
    {R : Type} [CommRing R] [Algebra K R] (x y : Y.Point R) :
    (show Z.Point R from ⟨(x*y).eval.comp p⟩) = (⟨x.eval.comp p⟩ : Z.Point R) * ⟨y.eval.comp p⟩ := by
  let k : R →ₐ[K] L ⊗[K] R := includeRight
  let i := (Y.restrictPoint L (L ⊗[K] R)).symm.toMonoidHom.comp (Point.extend k)
  let j := (Z.restrictPoint L (L ⊗[K] R)).toMonoidHom
  have he (t : Y.Point R) : Point.extend k (⟨t.eval.comp p⟩ : Z.Point R) = j (f.point (i t)) := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change k (t.eval (p c)) = (Z.restrictPoint L _ (f.point (i t))).eval c
    rw [restrictPoint_eval,Hom.point_eval,← h]
    exact (Y.restrictPoint_symm_one L _ (Point.extend k t) (p c)).symm
  have hi : Function.Injective (Point.extend (G := Z) k) := fun s t hst =>
    Point.ext (AlgHom.ext fun c => Rep.extension_injective (K := K) L R
      (congrArg (fun w => w.eval c) hst))
  apply hi
  rw [map_mul,he,he,he,map_mul,map_mul,map_mul]

theorem lift_descends {f : (Y.extendField L).Hom (Z.extendField L)}
    (hρ : CentralIsogeny ρ) (hf : (ρ.scalarExtension L).comp f = π.scalarExtension L)
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (hs : (Y.extendField L).separating) :
    ∃ u : Y.Hom Z, u.scalarExtension L = f := by
  let i : B →ₐ[K] L ⊗[K] B := includeRight
  let v := Scalar.restrict L f.pull
  have h : ∀ c, v c ∈ i.range := lift_coordinate hρ hf hp hs
  let e := AlgEquiv.ofInjective i (Rep.extension_injective L B)
  let p : C →ₐ[K] B := e.symm.toAlgHom.comp (v.codRestrict i.range h)
  have he (c : C) : 1 ⊗ₜ[K] p c = f.pull (1 ⊗ₜ[K] c) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨v c,h c⟩)
  let u : Y.Hom Z := ⟨p,coordinate_product p he⟩
  refine ⟨u,Hom.ext (Scalar.ext L fun c => ?_)⟩
  rw [Hom.scalarExtension_pull]
  exact he c

end PhaseTwo.CoverField
