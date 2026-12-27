import PhaseTwo.DLineCentral

/-! # Detecting commutation with a reduced group by its scalar points -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open scoped TensorProduct
open Algebra.TensorProduct

variable {R B : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]

theorem centralize_scalar {D : AffineGroup K B} (f : D.Hom G) (hd : D.separating)
    (g : G.Point R) (h : ∀ p : D.Point K, g * base R (f.point p) * g⁻¹ = base R (f.point p))
    (p : D.Point R) : g * f.point p * g⁻¹ = f.point p := by
  let i : G.Point (R ⊗[K] B) := Point.extend includeLeft g
  let j : D.Point (R ⊗[K] B) := ⟨includeRight⟩
  have left (x : D.Point R) :
      Point.extend (productMap (AlgHom.id K R) x.eval) i = g :=
    Point.ext (AlgHom.ext fun a => product_left _ _ (g.eval a))
  have right (x : D.Point R) :
      Point.extend (productMap (AlgHom.id K R) x.eval) (f.point j) = f.point x :=
    congrArg f.point (show Point.extend (productMap (AlgHom.id K R) x.eval) j = x from
      Point.ext (AlgHom.ext (product_right _ _)))
  have he : i * f.point j * i⁻¹ = f.point j := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply hd.specialize_ext
    intro x
    let e := productMap (AlgHom.id K R) (base R x).eval
    change (Point.extend e (i * f.point j * i⁻¹)).eval a =
      (Point.extend e (f.point j)).eval a
    dsimp only [e]
    rw [map_mul,map_mul,map_inv,left,right]
    exact congrArg (fun z : G.Point R => z.eval a) (h x)
  have hh := congrArg (Point.extend (productMap (AlgHom.id K R) p.eval)) he
  rwa [map_mul,map_mul,map_inv,left,right] at hh

theorem scaled_adj (g : G.Point R) (v : A →ₗ[K] R) (q : R) :
    G.adj g (q • v) = q • G.adj g v := by
  have right (f : A →ₗ[K] R) : G.conv f (q • v) = q • G.conv f v := by
    ext a
    change pair f (q • v) (G.Δ a) = q * pair f v (G.Δ a)
    induction G.Δ a using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,hs,ht,mul_add]
    | tmul a b => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]
  rw [adj,adj,right]
  ext a
  change pair (q • _) _ (G.Δ a) = q * pair _ _ (G.Δ a)
  induction G.Δ a using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add,map_add,hs,ht,mul_add]
  | tmul a b => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]

theorem scaled_lie (v : G.lie) (q : K) :
    G.scalarLie R (q • v) = algebraMap K R q • G.scalarLie R v := by
  ext a
  change algebraMap K R (q * v.val.lin a) = algebraMap K R q * algebraMap K R (v.val.lin a)
  rw [map_mul]


end
end PhaseTwo.DLine
