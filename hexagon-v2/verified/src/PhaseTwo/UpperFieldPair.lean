import PhaseTwo.UpperFieldInside
import PhaseTwo.CoverHopfTensor
import CharTwo.VertexSchemeRadical

/-! # Closed products of two factor subgroups and their coordinate maps -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    (f : D.Hom G) (v : H.Hom G)

/-- On each test algebra the two factors multiply bijectively onto
the points of the reduced hull of E. -/
structure Decomposes (f : D.Hom G) (v : H.Hom G) (E : Subgroup (G.Point K)) : Prop where
  unique : ∀ (S : Type) [CommRing S] [Algebra K S] (x y : D.Point S) (u w : H.Point S),
    f.point x * v.point u = f.point y * v.point w → x = y ∧ u = w
  image : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    g ∈ ((Hull.incl E).point (R := S)).range ↔
      ∃ (x : D.Point S) (u : H.Point S), f.point x * v.point u = g

def pairPull : A →ₐ[K] C ⊗[K] B := (Algebra.TensorProduct.map f.pull v.pull).comp G.Δ

theorem pair_eval (x : D.Point S) (u : H.Point S) (a : A) :
    productMap x.eval u.eval (pairPull f v a) = (f.point x * v.point u).eval a := by
  rw [pairPull,AlgHom.comp_apply,Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add,hp,hq]
  | tmul c b =>
    rw [map_tmul,productMap_apply_tmul,productMap_apply_tmul,Hom.point_eval,Hom.point_eval]

def pairFirst (p : C ⊗[K] B →ₐ[K] S) : D.Point S := ⟨p.comp includeLeft⟩
def pairSecond (p : C ⊗[K] B →ₐ[K] S) : H.Point S := ⟨p.comp includeRight⟩

theorem pair_product (p : C ⊗[K] B →ₐ[K] S) :
    productMap (p.comp includeLeft) (p.comp includeRight) = p := by
  apply AlgHom.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c b =>
    rw [productMap_apply_tmul,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul]
    change p ((c ⊗ₜ[K] (1:B)) * ((1:C) ⊗ₜ[K] b)) = _
    rw [tmul_mul_tmul,one_mul,mul_one]

theorem pair_point (p : C ⊗[K] B →ₐ[K] S) :
    f.point (pairFirst p) * v.point (pairSecond p) = (⟨p.comp (pairPull f v)⟩ : G.Point S) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [← pair_eval]
  change productMap (p.comp includeLeft) (p.comp includeRight) _ = _
  rw [pair_product]
  rfl

theorem pair_ext {p q : C ⊗[K] B →ₐ[K] S}
    (h : pairFirst (D := D) p = pairFirst q) (k : pairSecond (H := H) p = pairSecond q) :
    p = q := by
  have he : p.comp (includeLeft : C →ₐ[K] C ⊗[K] B) = q.comp includeLeft := congrArg Point.eval h
  have hf : p.comp (includeRight : B →ₐ[K] C ⊗[K] B) = q.comp includeRight := congrArg Point.eval k
  exact (pair_product p).symm.trans ((congrArg₂ productMap he hf).trans (pair_product q))

end PhaseTwo.UpperField
