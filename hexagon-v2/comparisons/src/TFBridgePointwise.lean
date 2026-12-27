import TFBridgeChart

/-!
# Scheme image versus pointwise image

With one fixed coordinate the doubled first vector is (1-w) of an
even-sum vector. With all coordinates negated, the pointwise image
on the primitive line instead detects squares of units.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open Direct (exponents)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

variable {n m r : ℕ} {k : Fin n} {R : Type} [CommRing R]

theorem exponent_sub (k : Fin n) (v z : Lattice n) :
    exponents k (v-z) = exponents k v - exponents k z := by
  funext i
  simp only [exponents,Pi.sub_apply,Finset.sum_sub_distrib]
  split <;> omega

theorem exponent_neg (k : Fin n) (v : Lattice n) :
    exponents k (-v) = -exponents k v := by
  funext i
  simp only [exponents,Pi.neg_apply,Finset.sum_neg_distrib]
  split <;> omega

theorem primitive_axis (c : Lattice m ≃ₗ[ℤ] Lattice n) (y : Lattice m)
    (hy : c y = -unitVector k) : ∃ b : Lattice m, pair b y = 1 := by
  refine ⟨fun i => -(c (unitVector i)) k,?_⟩
  have e := congrArg (fun v => c v k) (sum_unit y)
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,hy,
    Pi.neg_apply,unitVector,Pi.single_eq_same] at e
  simp only [Lattice.pair,neg_mul,Finset.sum_neg_distrib,unitVector]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ (y i)),e,neg_neg]

theorem ring_unit (t : Fin m → Rˣ) (i : Fin m) : ringCharacter (unitVector i) t = t i := by
  unfold ringCharacter unitVector
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same,zpow_one]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,zpow_zero]

variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

theorem difference_cochar [Algebra K R] (w : F.P ≃ₗ[ℤ] F.P) (v : F.Y) (u : Rˣ) :
    (SpringerDifferenceTorus.difference w).hom R (fun i => u ^ v i) =
      F.T.splitMap.hom R (fun i => u ^ (v - dualMap w.toLinearMap v) i) := by
  rw [SpringerDifferenceTorus.difference_apply]
  apply congrArg (F.T.splitMap.hom R)
  funext i
  change u ^ v i * (ringCharacter (w (unitVector i)) (fun j => u ^ v j))⁻¹ =
    u ^ (v i - dualMap w.toLinearMap v i)
  rw [eval_cochar,zpow_sub]
  rfl

variable (c : F.Y ≃ₗ[ℤ] Lattice n)
    (signs : ∀ v i, exponents k (c (dualMap w.toLinearMap v)) i =
      if i.val < r then -exponents k (c v) i else exponents k (c v) i)
include signs

omit [IsAlgClosed K] in
theorem spare_coordinate (hk : k.val < r) (hr : r < n) (y : F.Y) (hy : c y = -unitVector k) :
    ∃ v : F.Y, v - dualMap w.toLinearMap v = y := by
  let j : Fin n := ⟨r,hr⟩
  let z : Lattice n := unitVector k + unitVector j
  have hz : Even (∑ i, z i) := by
    refine ⟨1,?_⟩
    simp [z,unitVector,Pi.single_apply,Finset.sum_add_distrib]
  obtain ⟨v,hv⟩ := (Direct.even_sum_iff k z).mpr hz
  obtain ⟨x,rfl⟩ := c.surjective v
  refine ⟨x,c.injective (exponent_injective k ?_)⟩
  rw [map_sub,hy,exponent_axis,exponent_sub]
  funext i
  rw [Pi.sub_apply,signs,hv]
  by_cases hi : i.val < r
  · have hij : i ≠ j := fun e => hi.ne (congrArg Fin.val e)
    simp only [ite_eq_left hi,z,Pi.add_apply,unitVector,Pi.single_eq_of_ne hij,add_zero,
      Pi.single_apply]
    split <;> omega
  have hik : i ≠ k := by rintro rfl; contradiction
  rw [ite_eq_right hi,sub_self,ite_eq_right hik]

omit [IsAlgClosed K] in
theorem full_inversion (hr : n ≤ r) (t : Fin F.rank → Rˣ) :
    torusActRing w.toLinearMap t = t⁻¹ := by
  have hneg (v : F.Y) : dualMap w.toLinearMap v = -v := by
    apply c.injective
    apply exponent_injective k
    rw [map_neg,exponent_neg]
    funext i
    rw [signs,ite_eq_left (i.isLt.trans_le hr)]
    rfl
  funext i
  have he : w (unitVector i) = -unitVector i := by
    funext j
    rw [← pair_unit (w (unitVector i)) j,← pair_unit (-unitVector i) j,neg_pair,Lattice.Diagonal.unit_pair]
    exact congrFun (hneg (unitVector j)) i
  change ringCharacter (w (unitVector i)) t = (t i)⁻¹
  rw [he,ringCharacter_neg,ring_unit]

/-- A sharp test over the given ring, prior to any base change. -/
theorem pointwise [Algebra K R] (hk : k.val < r) (y : F.Y) (hy : c y = -unitVector k)
    (u : Rˣ) :
    (along F y).hom R (fun _ => u) ∈ ((SpringerDifferenceTorus.difference w).hom R).range ↔
      r < n ∨ ∃ z : Rˣ, z^2 = u := by
  by_cases hr : r < n
  · obtain ⟨v,hv⟩ := spare_coordinate c signs hk hr y hy
    exact iff_of_true ⟨fun i => u ^ v i,by rw [difference_cochar,hv,along_apply]⟩ (Or.inl hr)
  rw [or_iff_right hr]
  have he (t : Fin F.rank → Rˣ) : (SpringerDifferenceTorus.difference w).hom R t =
      F.T.splitMap.hom R (t^2) := by
    rw [SpringerDifferenceTorus.difference_apply,full_inversion c signs (le_of_not_gt hr),inv_inv,sq]
  rw [along_apply]
  constructor
  · rintro ⟨t,ht⟩
    rw [he] at ht
    obtain ⟨b,hb⟩ := primitive_axis c y hy
    have eq := congrArg (ringCharacter b) (F.T.splitMap_closed.1 R ht)
    rw [sq,ringCharacter_mul,eval_cochar,hb,zpow_one] at eq
    exact ⟨_,(sq _).trans eq⟩
  rintro ⟨z,rfl⟩
  refine ⟨fun i => z ^ y i,?_⟩
  rw [he]
  apply congrArg (F.T.splitMap.hom R)
  funext i
  rw [Pi.pow_apply,sq,sq,mul_zpow]

theorem jet_obstruction [CharP K 2] {alt : Bool} {π : G.Hom (special K n alt)}
    (a : Axis π) (hk : k.val < r) (hr : r = n) (y : F.Y) (hy : c y = -unitVector k)
    (mark : ∀ (S : Type) [CommRing S] [Algebra K S] (u : Sˣ) (hu : u.val^2 = 1),
      (along F y).hom S (fun _ => u) = a.point u.val hu) :
    a.point (unitJet K) (unitJet_sq K) ∉
      ((SpringerDifferenceTorus.difference w).hom (DualRing K)).range := by
  have h : unitJet K * unitJet K = 1 := (sq _).symm.trans (unitJet_sq K)
  let u : (DualRing K)ˣ := ⟨unitJet K,unitJet K,h,h⟩
  have e := pointwise c signs hk y hy u
  rw [mark _ u (unitJet_sq K)] at e
  intro hx
  rcases e.mp hx with hn|⟨z,hz⟩
  · omega
  apply nonsquare K z.val
  rw [← Units.val_pow_eq_pow_val,hz]

#print axioms primitive_axis
#print axioms difference_cochar
#print axioms spare_coordinate
#print axioms full_inversion
#print axioms pointwise
#print axioms jet_obstruction
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
