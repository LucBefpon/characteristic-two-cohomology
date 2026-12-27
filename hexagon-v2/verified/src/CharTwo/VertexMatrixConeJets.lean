import CharTwo.VertexMatrixConeClosed
import CharTwo.SymbolJet

/-!
# Dual-number points over any commutative test algebra

The test ring here is S[X]/(X²). The linear coefficient recovers
the derivation at the identity, and the matrix 1 + X m has inverse
1 - X m in this ring.
-/
namespace CharTwo.AffineGroup.DualTest
open Symbol.Jets Polynomial
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

def origin (K S : Type) [Field K] [CommRing S] [Algebra K S] :
    Trunc S 2 →ₐ[K] S :=
  Ideal.Quotient.liftₐ _ (Arc.atScalar S (0 : K)) (by
    intro x hx
    rw [Arc.atScalar_zero]
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hx) 0 (by decide))

theorem origin_cut (p : S[X]) : origin K S (cut K 2 p) = p.coeff 0 := Arc.atScalar_zero _

def representative (K S : Type) [Field K] [CommRing S] [Algebra K S] :
    Trunc S 2 →ₗ[K] S[X] :=
  ((cut K (B := S) 2).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cut_surjective (K := K) 2))).choose

theorem cut_representative (u : Trunc S 2) : cut K 2 (representative K S u) = u :=
  LinearMap.congr_fun ((cut K (B := S) 2).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cut_surjective (K := K) 2))).choose_spec u

def slope (K S : Type) [Field K] [CommRing S] [Algebra K S] : Trunc S 2 →ₗ[K] S :=
  ((lcoeff S 1).restrictScalars K).comp (representative K S)

theorem slope_cut (p : S[X]) : slope K S (cut K 2 p) = p.coeff 1 :=
  coeff_eq (cut_representative _) (by decide : 1 < 2)

theorem slope_mul (u v : Trunc S 2) :
    slope K S (u*v) = origin K S u * slope K S v + origin K S v * slope K S u := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) 2 u
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) 2 v
  rw [←map_mul,slope_cut,slope_cut,slope_cut,origin_cut,origin_cut,mul_comm (q.coeff 0)]
  change (p*q).coeff (0+1) = _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

theorem slope_derives (x : G.Point (Trunc S 2)) :
    DerivesAt (Point.extend (origin K S) x) ((slope K S).comp x.eval.toLinearMap) := by
  intro a b
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,slope_mul]
  rfl

variable {v : A →ₗ[K] S}

def direction (h : DerivesAt (1 : G.Point S) v) : Symbol.Direction G S where
  v := v
  product a b := by rw [h a b,Point.one_eval,Point.one_eval,Algebra.smul_def,Algebra.smul_def]

def point (h : DerivesAt (1 : G.Point S) v) : G.Point (Trunc S 2) :=
  ⟨(direction h).firstJet⟩

theorem point_slope (h : DerivesAt (1 : G.Point S) v) :
    (slope K S).comp (point h).eval.toLinearMap = v := by
  apply LinearMap.ext
  intro a
  change slope K S (cut K 2 ((direction h).first a)) = _
  rw [slope_cut]
  exact (direction h).first_one a

theorem point_origin (h : DerivesAt (1 : G.Point S) v) :
    Point.extend (origin K S) (point h) = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change origin K S (cut K 2 ((direction h).first a)) = _
  rw [origin_cut]
  exact (direction h).first_zero a

def epsilon (S : Type) [CommRing S] : Trunc S 2 :=
  Ideal.Quotient.mk _ (X : S[X])

theorem epsilon_square (S : Type) [CommRing S] : epsilon S * epsilon S = 0 := by
  rw [epsilon,←map_mul,←sq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable [DecidableEq ι]

def identityPlus (m : Matrix ι ι S) : Matrix ι ι (Trunc S 2) :=
  1 + epsilon S • m.map (algebraMap S (Trunc S 2))

theorem identityPlus_apply (m : Matrix ι ι S) (i j : ι) :
    identityPlus m i j = cut K 2 (C ((1 : Matrix ι ι S) i j) + X * C (m i j)) := by
  rw [identityPlus,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
    map_add,map_mul,Matrix.one_apply,Matrix.one_apply]
  split
  · rw [map_one,map_one]
    rfl
  rw [map_zero,map_zero]
  rfl

theorem origin_identityPlus (m : Matrix ι ι S) :
    (identityPlus m).map (origin K S) = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,identityPlus_apply (K := K),origin_cut,coeff_add,
    coeff_C_zero,coeff_X_mul_zero,add_zero]

theorem slope_identityPlus (m : Matrix ι ι S) :
    (identityPlus m).map (slope K S) = m := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,identityPlus_apply (K := K),slope_cut,coeff_add,coeff_C,
    ite_eq_right one_ne_zero,zero_add,coeff_X_mul _ 0,coeff_C_zero]

theorem identityPlus_zero : identityPlus (0 : Matrix ι ι S) = 1 := by
  rw [identityPlus,Matrix.map_zero _ (map_zero _),smul_zero,add_zero]

variable [Fintype ι]

theorem identityPlus_mul (m n : Matrix ι ι S) :
    identityPlus m * identityPlus n = identityPlus (m+n) := by
  have hz (u v : Matrix ι ι (Trunc S 2)) : (epsilon S • u) * (epsilon S • v) = 0 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [mul_mul_mul_comm,epsilon_square,zero_mul]
  rw [identityPlus,identityPlus,identityPlus,Matrix.map_add _ (map_add _),
    add_mul,one_mul,mul_add,mul_one,hz,add_zero,smul_add,add_assoc,add_comm (epsilon S • _)]

theorem identityPlus_inv (m : Matrix ι ι S) :
    (identityPlus m)⁻¹ = identityPlus (-m) := by
  apply Matrix.inv_eq_left_inv
  rw [identityPlus_mul,neg_add_cancel,identityPlus_zero]

end
end CharTwo.AffineGroup.DualTest
