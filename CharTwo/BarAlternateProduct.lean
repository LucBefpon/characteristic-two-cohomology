import CharTwo.BarAlternateCohomology

/-!
# Products of Hom cohomology classes by lifting cocycles

A cocycle z of degree p on any resolution lifts to a degree p
endomorphism F. For a second cocycle w of degree q the cohomology
product is represented by F ∘ w. All choices of F give the same
class, in all degrees including p=0 or q=0.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    [CharP K 2] (R : Model ε) {p q : ℕ}


def fromHom (q : ℕ) : R.Cohomology q →ₗ[K] R.Ext :=
  (R.grade q).subtype.comp (R.cohomologyEquiv q).symm.toLinearMap

theorem fromHom_injective (q : ℕ) : Function.Injective (R.fromHom q) :=
  Subtype.val_injective.comp (R.cohomologyEquiv q).symm.injective

theorem fromHom_mem (x : R.Cohomology q) : R.fromHom q x ∈ R.grade q :=
  ((R.cohomologyEquiv q).symm x).property

theorem fromHom_apply (x : R.grade q) : R.fromHom q (R.cohomologyEquiv q x) = x.val :=
  congrArg Subtype.val ((R.cohomologyEquiv q).symm_apply_apply x)

theorem fromHom_restrict (F : R.cycles) (hF : R.Raises R F.val q) :
    R.fromHom q (R.classOf q (R.restrict F hF)) = R.cls F := by
  let x : R.grade q := ⟨R.cls F,F,hF,rfl⟩
  rw [← R.cohomologyEquiv_apply x F hF rfl,R.fromHom_apply]

theorem fromHom_range (q : ℕ) : LinearMap.range (R.fromHom q) = R.grade q := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact R.fromHom_mem x
  exact fun x hx => ⟨_,R.fromHom_apply ⟨x,hx⟩⟩

def product (x : R.Cohomology p) (y : R.Cohomology q) : R.Cohomology (p+q) :=
  R.cohomologyEquiv _ ⟨R.fromHom p x * R.fromHom q y,
    R.mul_mem_grade (R.fromHom_mem x) (R.fromHom_mem y)⟩

theorem fromHom_product (x : R.Cohomology p) (y : R.Cohomology q) :
    R.fromHom _ (R.product x y) = R.fromHom _ x * R.fromHom _ y := R.fromHom_apply _

def post (F : R.cycles) (hF : R.Raises R F.val p) (w : R.Z q) : R.Z (p+q) :=
  ⟨F.val.comp w.val,fun c => by rw [add_comm p q]; exact hF q _ (w.property.1 c),
    fun c => by rw [LinearMap.comp_apply,R.closed F _,w.property.2,map_zero]⟩

theorem product_lift (z : R.Z p) (w : R.Z q) (F : R.cycles) (hF : R.Raises R F.val p)
    (h : ∀ c, F.val (R.start c) = z.val c) :
    R.product (R.classOf p z) (R.classOf q w) = R.classOf _ (R.post F hF w) := by
  have he : R.restrict F hF = z := Subtype.ext (LinearMap.ext h)
  obtain ⟨G,hG,rfl⟩ := R.restrict_surjective w
  apply R.fromHom_injective
  rw [R.fromHom_product,← he,R.fromHom_restrict,R.fromHom_restrict,← map_mul]
  exact (R.fromHom_restrict (F*G) (hF.comp hG)).symm

theorem product_class (F G : R.cycles) (hF : R.Raises R F.val p) (hG : R.Raises R G.val q) :
    R.product (R.classOf p (R.restrict F hF)) (R.classOf q (R.restrict G hG)) =
      R.classOf _ (R.restrict (F*G) (hF.comp hG)) :=
  R.product_lift _ _ F hF (fun _ => rfl)

theorem product_any (z : R.Z p) (w : R.Z q) :
    ∃ F : R.cycles, ∃ hF : R.Raises R F.val p,
      (∀ c, F.val (R.start c) = z.val c) ∧
      R.product (R.classOf p z) (R.classOf q w) = R.classOf _ (R.post F hF w) := by
  obtain ⟨F,hF,rfl⟩ := R.restrict_surjective z
  exact ⟨F,hF,fun _ => rfl,R.product_lift _ _ _ hF (fun _ => rfl)⟩

variable (S : Model ε)

def cohomologyTransport (q : ℕ) : R.Cohomology q ≃ₗ[K] S.Cohomology q :=
  (R.cohomologyEquiv q).symm.trans <|
    (LinearEquiv.ofSubmodules (R.equiv S).toLinearEquiv _ _ (R.equiv_grade S q)).trans
      (S.cohomologyEquiv q)

theorem fromHom_transport (x : R.Cohomology q) :
    S.fromHom _ (R.cohomologyTransport S q x) = R.equiv S (R.fromHom q x) := by
  apply S.fromHom_apply

theorem transport_product (x : R.Cohomology p) (y : R.Cohomology q) :
    R.cohomologyTransport S _ (R.product x y) =
      S.product (R.cohomologyTransport S _ x) (R.cohomologyTransport S _ y) := by
  apply S.fromHom_injective
  rw [R.fromHom_transport,R.fromHom_product,S.fromHom_product,
    R.fromHom_transport,R.fromHom_transport,map_mul]

variable {R S}
namespace Comparison

def onCycles (u : R.Comparison S) (z : R.Z q) : S.Z q :=
  ⟨u.map.comp z.val,fun c => u.degree q _ (z.property.1 c),
    fun c => by rw [LinearMap.comp_apply,u.chain _,z.property.2,map_zero]⟩

theorem natural (u : R.Comparison S) (z : R.Z q) :
    R.cohomologyTransport S q (R.classOf q z) = S.classOf q (u.onCycles z) := by
  obtain ⟨F,hF,rfl⟩ := R.restrict_surjective z
  let v := S.compare R
  have he : u.onCycles (R.restrict F hF) = S.restrict (u.conjugate v F) (u.conjugate_degree v hF) := by
    apply Subtype.ext
    ext c
    change u.map (F.val (R.start c)) = u.map (F.val (v.map (S.start c)))
    rw [v.start]
  apply S.fromHom_injective
  rw [he,R.fromHom_transport,R.fromHom_restrict,R.equiv_cls S u v,S.fromHom_restrict]

theorem independent (u v : R.Comparison S) (z : R.Z q) :
    S.classOf q (u.onCycles z) = S.classOf q (v.onCycles z) :=
  (u.natural z).symm.trans (v.natural z)

end Comparison

end
end CharTwo.Bar.Alternate.Model
