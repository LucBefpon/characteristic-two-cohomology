import IndBProduct
import CharTwo.BarGradedSections

/-!
The externally graded algebra of sections on G/B⁻. Multiplication is
defined on the new spaces by fibre multiplication. Its laws are checked
in arbitrary frames, independently of the release's section sum.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped DirectSum
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (R : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

abbrev Piece (i : d.Λ) := Sections d red i.val R

def mulPiece {i j : d.Λ} (x : Piece d red R i) (y : Piece d red R j) :
    Piece d red R (i+j) :=
  product d red i.val j.val x y

def onePiece : Piece d red R 0 := unit d red R

variable {d red R}

theorem value_zero (a : F.P) (f : R →ₐ[K] S) (g : G.Point S) :
    (0 : Sections d red a R).value f g = 0 := by
  rw [←H0.linear_eval,map_zero]
  exact map_zero (Algebra.TensorProduct.productMap f g.eval)

theorem homogeneous_ext {x y : GradedMonoid (Piece d red R)} (h : x.fst = y.fst)
    (he : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
      x.snd.value f g = y.snd.value f g) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at h
  subst j
  exact congrArg (GradedMonoid.mk i) (H0.ext he)

variable (d red R)

instance pieceRing : DirectSum.GCommRing (Piece d red R) where
  mul := mulPiece d red R
  one := onePiece d red R
  mul_zero := by
    intro i j x
    apply H0.ext
    intro S _ _ f g
    change (product d red i.val j.val x 0).value f g = _
    rw [product_value,value_zero,mul_zero,value_zero]
  zero_mul := by
    intro i j y
    apply H0.ext
    intro S _ _ f g
    change (product d red i.val j.val 0 y).value f g = _
    rw [product_value,value_zero,zero_mul,value_zero]
  add_mul := by
    intro i j x y z
    apply H0.ext
    intro S _ _ f g
    change (product d red i.val j.val (x+y) z).value f g =
      (product d red i.val j.val x z + product d red i.val j.val y z).value f g
    rw [product_value,H0.value_add,H0.value_add,product_value,product_value,add_mul]
  mul_add := by
    intro i j x y z
    apply H0.ext
    intro S _ _ f g
    change (product d red i.val j.val x (y+z)).value f g =
      (product d red i.val j.val x y + product d red i.val j.val x z).value f g
    rw [product_value,H0.value_add,H0.value_add,product_value,product_value,mul_add]
  one_mul := by
    rintro ⟨i,x⟩
    apply homogeneous_ext (zero_add i)
    intro S _ _ f g
    change (product d red 0 i.val (unit d red R) x).value f g = x.value f g
    rw [product_value,unit_value,one_mul]
  mul_one := by
    rintro ⟨i,x⟩
    apply homogeneous_ext (add_zero i)
    intro S _ _ f g
    change (product d red i.val 0 x (unit d red R)).value f g = x.value f g
    rw [product_value,unit_value,mul_one]
  mul_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply homogeneous_ext (add_comm i j)
    intro S _ _ f g
    change (product d red i.val j.val x y).value f g =
      (product d red j.val i.val y x).value f g
    rw [product_value,product_value,mul_comm]
  mul_assoc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    apply homogeneous_ext (add_assoc i j k)
    intro S _ _ f g
    change (product d red (i.val+j.val) k.val (product d red i.val j.val x y) z).value f g =
      (product d red i.val (j.val+k.val) x (product d red j.val k.val y z)).value f g
    simp only [product_value,mul_assoc]
  gnpow_zero' := @GradedMonoid.GMonoid.gnpowRec_zero d.Λ (Piece d red R) _
    ⟨mulPiece d red R⟩ ⟨onePiece d red R⟩
  gnpow_succ' := @GradedMonoid.GMonoid.gnpowRec_succ d.Λ (Piece d red R) _
    ⟨mulPiece d red R⟩ ⟨onePiece d red R⟩
  natCast n := n • onePiece d red R
  natCast_zero := zero_smul ℕ _
  natCast_succ n := by rw [add_smul,one_smul]
  intCast n := n • onePiece d red R
  intCast_ofNat _ := natCast_zsmul _ _
  intCast_negSucc_ofNat _ := negSucc_zsmul _ _

instance pieceSemiring : DirectSum.GCommSemiring (Piece d red R) :=
  (pieceRing d red R).toGCommSemiring

instance pieceAlgebra : DirectSum.GAlgebra R (Piece d red R) where
  toFun := { toFun := fun r => r • onePiece d red R
             map_zero' := zero_smul _ _
             map_add' := fun r s => add_smul r s _ }
  map_one := one_smul _ _
  map_mul := by
    intro r s
    apply homogeneous_ext (zero_add 0).symm
    intro S _ _ f g
    change ((r*s) • unit d red R).value f g =
      (product d red 0 0 (r • unit d red R) (s • unit d red R)).value f g
    simp only [H0.value_smul,product_value,unit_value,map_mul,mul_one]
  commutes := fun _ _ => GradedMonoid.GCommMonoid.mul_comm _ _
  smul_def := by
    rintro r ⟨i,x⟩
    apply homogeneous_ext (zero_add i).symm
    intro S _ _ f g
    change (r • x).value f g = (product d red 0 i.val (r • unit d red R) x).value f g
    rw [product_value,H0.value_smul,H0.value_smul,unit_value,mul_one]

abbrev SectionAlgebra := ⨁ i : d.Λ, Piece d red R i

instance sectionRing : CommRing (SectionAlgebra d red R) :=
  DirectSum.commRing (Piece d red R)

def entry (i : d.Λ) : Piece d red R i →ₗ[R] SectionAlgebra d red R :=
  DirectSum.lof R d.Λ (Piece d red R) i

theorem entry_mul {i j : d.Λ} (x : Piece d red R i) (y : Piece d red R j) :
    entry d red R i x * entry d red R j y =
      entry d red R (i+j) (product d red i.val j.val x y) :=
  DirectSum.of_mul_of x y

theorem entry_one : entry d red R 0 (unit d red R) = 1 := rfl

#print axioms pieceRing
#print axioms pieceAlgebra
#print axioms entry_mul
end IndB.Borel
