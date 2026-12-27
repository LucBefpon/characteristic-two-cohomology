import PhaseTwo.ManuscriptEarlyProjectiveFunctor

/-! # A finite type affine presentation of the projective matrix functor -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open MvPolynomial
variable (K)
abbrev Poly := MvPolynomial (J × J) K

def generic (i j k l : I) : Poly K := X ((i,l),(j,k))

inductive Relation : Poly K → Prop
  | flat (i j k l p q r s : I) : Relation (generic K i j k l * generic K p q r s -
      generic K i j r s * generic K p q k l)
  | left (i l : I) : Relation ((∑ j, generic K i j j l) - C ((1 : Mat K) i l))
  | right (j k : I) : Relation ((∑ i, generic K i j k i) - C ((1 : Mat K) k j))

def ideal : Ideal (Poly K) := Ideal.span {a | Relation K a}
abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)
def entry (i j k l : I) : Coord K := quotient K (generic K i j k l)

variable [Algebra K R]

theorem unit_map {A : Type} [CommRing A] [Algebra K A] (f : Poly K →ₐ[K] A) (i j : I) :
    f (C ((1 : Mat K) i j)) = (1 : Mat A) i j := by
  simp [Matrix.one_apply]

def genericPoint : Ratios (Coord K) where
  matrix := Matrix.of fun x y => entry K x.1 y.1 y.2 x.2
  valid := by
    have h (a : Poly K) (ha : Relation K a) : quotient K a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ha)
    constructor
    · intro i j k l p q r s
      have e := h _ (.flat i j k l p q r s)
      rw [map_sub,map_mul,map_mul,sub_eq_zero] at e
      exact e
    · intro i l
      have e := h _ (.left i l)
      rw [map_sub,map_sum,unit_map,sub_eq_zero] at e
      exact e
    · intro j k
      have e := h _ (.right j k)
      rw [map_sub,map_sum,unit_map,sub_eq_zero] at e
      exact e

def evaluate (x : Ratios R) : Coord K →ₐ[K] R := by
  let f := aeval (R := K) (fun t : J × J => x.matrix t.1 t.2)
  have vf (i j k l : I) : f (generic K i j k l) = x.matrix (i,l) (j,k) := aeval_X _ _
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    change f a = 0
    cases ha with
    | flat i j k l p q r s => rw [map_sub,map_mul,map_mul,vf,vf,vf,vf,x.valid.flat,sub_self]
    | left i l => simp only [map_sub,map_sum,vf,x.valid.left,unit_map,sub_self]
    | right j k => simp only [map_sub,map_sum,vf,x.valid.right,unit_map,sub_self]
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_entry (x : Ratios R) (i j k l : I) :
    evaluate K x (entry K i j k l) = x.matrix (i,l) (j,k) :=
  aeval_X (R := K) (fun t : J × J => x.matrix t.1 t.2) ((i,l),(j,k))

end
end PhaseTwo.Manuscript.Projective
