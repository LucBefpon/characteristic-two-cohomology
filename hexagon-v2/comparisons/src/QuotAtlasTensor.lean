import QuotAtlasComposition

/-! The actual product open in Spec (R ⊗ K[G]). -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K R A S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] {U : Set R} {G : AffineGroup K A}

def overGroup (_G : AffineGroup K A) (U : Set R) : Set (R ⊗[K] A) :=
  includeLeft (S := K) '' U

theorem prod_cover (p : R ⊗[K] A →ₐ[K] S) :
    Covers p (overGroup G U) ↔ Covers (p.comp (includeLeft (S := K))) U := by
  rw [Covers,Covers,overGroup,Set.image_image]
  rfl

def pack (p : Test K U S) (g : G.Point S) : Test K (overGroup G U) S :=
  ⟨productMap p.val g.eval,(prod_cover _).mpr (by
    rw [show (productMap p.val g.eval).comp (includeLeft (S := K)) = p.val
      from AlgHom.ext (product_left _ _)]
    exact p.property)⟩

def first (p : Test K (overGroup G U) S) : Test K U S :=
  ⟨_,(prod_cover p.val).mp p.property⟩

def second (p : Test K (overGroup G U) S) : G.Point S := ⟨p.val.comp includeRight⟩

theorem first_pack (p : Test K U S) (g : G.Point S) : first (pack p g) = p :=
  Subtype.ext (AlgHom.ext (product_left _ _))

theorem second_pack (p : Test K U S) (g : G.Point S) : second (pack p g) = g :=
  Point.ext (AlgHom.ext (product_right _ _))

theorem pack_parts (p : Test K (overGroup G U) S) : pack (first p) (second p) = p := by
  apply Subtype.ext
  apply AlgHom.ext
  intro z
  change productMap (p.val.comp (includeLeft (S := K))) (p.val.comp includeRight) z = p.val z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul r a =>
    rw [productMap_apply_tmul,AlgHom.comp_apply,AlgHom.comp_apply,←map_mul,
      includeLeft_apply,includeRight_apply,tmul_mul_tmul,mul_one,one_mul]

theorem push_pack (l : S →ₐ[K] T) (p : Test K U S) (g : G.Point S) :
    push l (pack p g) = pack (push l p) (Point.extend l g) :=
  Subtype.ext (AlgHom.ext fun _ => product_apply _ _ _ _)

def productTest (G : AffineGroup K A) (U : Set R) (S : Type) [CommRing S] [Algebra K S] :
    Test K (overGroup G U) S ≃ Test K U S × G.Point S where
  toFun p := (first p,second p)
  invFun t := pack t.1 t.2
  left_inv := pack_parts
  right_inv _ := Prod.ext (first_pack _ _) (second_pack _ _)

def prodSlice (g : G.Point K) (U : Set R) :
    Morphism (represented K U) (represented K (overGroup G U)) where
  app p := pack p (base _ g)
  nat l p := by
    change push l (pack p (base _ g)) = _
    rw [push_pack,extend_base]

theorem pack_injective {p q : Test K (overGroup G U) S}
    (hf : first p = first q) (hg : second p = second q) : p = q :=
  (productTest G U S).injective (Prod.ext hf hg)

theorem prod_natural (l : S →ₐ[K] T) (p : Test K (overGroup G U) S) :
    productTest G U T (push l p) =
      (push l (first p),Point.extend l (second p)) := rfl

#print axioms productTest
#print axioms prod_natural

end
end QuotAtlas
