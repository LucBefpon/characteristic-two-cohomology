import CharTwo.SymbolAdjunctionBorel
import CharTwo.SymbolAdjunctionTensor

/-!
# The Cartan product under the rational induction adjunction

For any two integral weights, multiplying sections pointwise is a
morphism of rational modules on their tensor product. Under Frobenius
reciprocity its composite with two equivariant maps corresponds to
the ordinary tensor product of the two linear functionals.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Representation
noncomputable section
set_option autoImplicit false
variable {K A M N S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data) (red : G.Reductive) (a b : F.P)

def multiplySections : d.nabla a →ₗ[K] d.nabla b →ₗ[K] d.nabla (a+b) where
  toFun x := {
    toFun y := ⟨x.val * y.val,d.nabla_mul x.property y.property⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' c y := Subtype.ext (mul_smul_comm c x.val y.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (add_mul x.val y.val z.val)
  map_smul' c x := LinearMap.ext fun y => Subtype.ext (smul_mul_assoc c x.val y.val)

local notation "sep" => G.separating_of_smooth red.smooth

def cartanPair : ((d.costandard red a).tensor (d.costandard red b) sep).homSpace
    (d.costandard red (a+b)) := by
  refine ⟨TensorProduct.lift (d.multiplySections a b),?_⟩
  rw [mem_homSpace,intertwines_points sep]
  intro g z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [tensor_points,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    simp only [costandard,Induced.onPoints]
    rfl

theorem cartanPair_apply (x : d.nabla a) (y : d.nabla b) (g : G.Point K) :
    ((d.cartanPair red a b).val (x ⊗ₜ[K] y)).val g = x.val g * y.val g := rfl

theorem cartanPair_coordinate (x : d.nabla a) (y : d.nabla b) :
    d.sectionCoordinate red (a+b) ((d.cartanPair red a b).val (x ⊗ₜ[K] y)) =
      d.sectionCoordinate red a x * d.sectionCoordinate red b y := by
  apply sep
  intro g
  rw [map_mul,d.coordinate_value,d.coordinate_value,d.coordinate_value,d.cartanPair_apply]

theorem cartanPair_test (x : d.nabla a) (y : d.nabla b) (g : G.Point S) :
    g.eval (d.sectionCoordinate red (a+b) ((d.cartanPair red a b).val (x ⊗ₜ[K] y))) =
      g.eval (d.sectionCoordinate red a x) * g.eval (d.sectionCoordinate red b y) := by
  rw [d.cartanPair_coordinate,map_mul]

theorem cartanPair_incl (i k : d.Λ) (x : d.nabla i.val) (y : d.nabla k.val) :
    d.cartanFamily.incl (i+k) ((d.cartanPair red i.val k.val).val (x ⊗ₜ[K] y)) =
      d.cartanFamily.incl i x * d.cartanFamily.incl k y :=
  (d.cartanFamily.incl_mul (i := i) (j := k) x y).symm

variable (V : G.Representation M) (W : G.Representation N)

def productSections (p : V.homSpace (d.costandard red a))
    (q : W.homSpace (d.costandard red b)) :
    (V.tensor W sep).homSpace (d.costandard red (a+b)) :=
  HomSpace.comp (d.cartanPair red a b) (HomSpace.tensor sep p q)

theorem adjunction_product (p : V.homSpace (d.costandard red a))
    (q : W.homSpace (d.costandard red b)) :
    (d.adjunction red (a+b) (V.tensor W sep) (d.productSections red a b V W p q)).val =
      (LinearMap.mul' K K).comp
        (TensorProduct.map (d.adjunction red a V p).val (d.adjunction red b W q).val) := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,d.adjunction_apply,
    d.adjunction_apply,d.adjunction_apply]
  change ((d.cartanPair red a b).val (TensorProduct.map p.val q.val (x ⊗ₜ[K] y))).val 1 = _
  rw [TensorProduct.map_tmul,d.cartanPair_apply]
  rfl

theorem adjunction_inverse_product
    (l : (V.pullAlong (Hull.incl F.minus)).homSpace (d.lowerCharacter red a).line)
    (k : (W.pullAlong (Hull.incl F.minus)).homSpace (d.lowerCharacter red b).line) :
    ∃! m : ((V.tensor W sep).pullAlong (Hull.incl F.minus)).homSpace
      (d.lowerCharacter red (a+b)).line,
      m.val = (LinearMap.mul' K K).comp (TensorProduct.map l.val k.val) ∧
      (d.adjunction red (a+b) (V.tensor W sep)).symm m =
        d.productSections red a b V W ((d.adjunction red a V).symm l)
          ((d.adjunction red b W).symm k) := by
  let p := d.productSections red a b V W ((d.adjunction red a V).symm l)
    ((d.adjunction red b W).symm k)
  let e := d.adjunction red (a+b) (V.tensor W sep)
  have he : (e p).val = (LinearMap.mul' K K).comp (TensorProduct.map l.val k.val) := by
    unfold e p
    rw [d.adjunction_product,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact ⟨e p,⟨he,e.symm_apply_apply p⟩,fun _ h => Subtype.ext (h.1.trans he.symm)⟩

end
end CharTwo.AffineGroup.Flag.Data
