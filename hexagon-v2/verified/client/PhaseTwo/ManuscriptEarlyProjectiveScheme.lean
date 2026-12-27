import PhaseTwo.ManuscriptEarlyProjectiveCoordinates

/-! # The affine group scheme of projective transformations -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

variable (K) [Algebra K R]

theorem hom_ext {p q : Coord K →ₐ[K] R}
    (h : ∀ i j k l, p (entry K i j k l) = q (entry K i j k l)) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext (fun t =>
    h t.1.1 t.2.1 t.2.2 t.1.2))

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Ratios R where
  toFun p := Ratios.map p.toRingHom (genericPoint K)
  invFun := evaluate K
  left_inv _ := hom_ext K fun i j k l => eval_entry K _ i j k l
  right_inv x := Ratios.ext (Matrix.ext fun i j => eval_entry K x i.1 j.1 j.2 i.2)

def coordinates : (projective K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := rfl

abbrev group := (coordinates K).groupScheme

def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Ratios R :=
  (coordinates K).points R

theorem points_entry (x : (group K).Point R) (i j k l : I) :
    (points K R x).matrix (i,l) (j,k) = x.eval (entry K i j k l) := rfl

theorem points_symm_eval (x : Ratios R) (i j k l : I) :
    ((points K R).symm x).eval (entry K i j k l) = x.matrix (i,l) (j,k) :=
  eval_entry K x i j k l

theorem counit (i j k l : I) :
    (group K).ε (entry K i j k l) = (1 : Mat K) i j * (1 : Mat K) k l :=
  (eval_entry K 1 i j k l).trans (one_pair i j k l)

theorem points_mul (x y : (group K).Point R) (i j k l : I) :
    (x*y).eval (entry K i j k l) =
      ∑ u, ∑ v, x.eval (entry K i u v l) * y.eval (entry K u j k v) := by
  rw [← points_entry,map_mul,Ratios.mul,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

end
end PhaseTwo.Manuscript.Projective
