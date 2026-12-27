import CharTwo.VertexHaarReverse
import CharTwo.MiddleProduct

/-!
# The Haar trace formula on the two-sided big cell

The trace is obtained intrinsically on the affine coordinate ring.
Its Laurent expansion agrees with the required character shift on the
entire chart, including arbitrary upper unipotent translates.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.SectionData

open CharTwo.AffineGroup.Cartier CharTwo.Lattice Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)

omit [CharP K 2] in
theorem middle_right_index {x y : A} (c : F.P)
    (h : ∀ t, G.regular x ((F.T.τ t)⁻¹*q.representative.n) =
      (character c t : K) * G.regular y (F.T.τ t)⁻¹) (b : F.P) :
    q.middle (c+b) x 1 1 = G.ε (d.rightSplit.proj (-b) y) := by
  classical
  let p : F.P → F.P := fun a => c-a
  have hp (a : F.P) : p (p a) = a := sub_sub_cancel _ _
  have hinj : Function.Injective p := Function.LeftInverse.injective hp
  let U := insert (c+b) (d.regular_split.support (G.regularL 1 x) ∪ (d.rightSplit.support y).image p)
  have hx : d.regular_split.support (G.regularL 1 x) ⊆ U :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hy : d.rightSplit.support y ⊆ U.image p := fun a ha =>
    Finset.mem_image.mpr ⟨p a,Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ha)),hp _⟩
  have hy' : ∑ a ∈ U.image p, d.rightSplit.proj a y = y :=
    (Finset.sum_subset hy (fun _ _ ha => d.rightSplit.zero_outside ha)).symm.trans
      (d.rightSplit.sum_proj y)
  have hb : p (c+b) = -b := by unfold p;abel
  rw [← hb]
  apply coefficient_eq (K := K) U (fun a => q.middle a x 1 1)
    (fun a => G.ε (d.rightSplit.proj (p a) y)) _ _ (Finset.mem_insert_self _ _)
  intro t
  simp only [smul_eq_mul]
  rw [← Finset.sum_subset hx (fun a _ ha => by rw [q.middle_outside ha, mul_zero]),
    q.middle_sum,inv_one,one_mul,mul_one,h]
  conv_lhs => rw [← hy',map_sum,Finset.sum_apply,Finset.sum_image hinj.injOn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : G.regular (d.rightSplit.proj (p i) y) (F.T.τ t)⁻¹ =
      (character (p i) t⁻¹ : K) * G.ε (d.rightSplit.proj (p i) y) := by
    rw [← one_mul (F.T.τ t)⁻¹,← G.regular_right,← map_inv,d.right_eig,
      map_smul,Pi.smul_apply,smul_eq_mul,G.regular_one]
  rw [he,← mul_assoc,← Units.val_mul,character_inv,← character_neg,← character_add,
    ← sub_eq_add_neg,show c - p i = i from hp i]

variable [Algebra.FiniteType K A] (h : q.parameters.RootSpaces)

omit [Algebra.FiniteType K A] in
theorem integral_index (x : A) (b : F.P) :
    q.middle (b+b) (q.integral x) 1 1 = G.ε (d.rightSplit.proj (-(b+b)) (q.doubleRight x)) := by
  have h := q.middle_right_index (x := q.integral x) (y := d.evenProject (q.doubleRight x))
    0 (fun t => by
      rw [integral_apply,G.regular_right,mul_inv_cancel_right,character_zero,Units.val_one,one_mul])
    (b+b)
  rw [zero_add,d.proj_evenProject,ite_eq_left (show evenWeight (-(b+b)) from ⟨_,rfl⟩)] at h
  exact h

include h

theorem middle_integral_identity (x : A) (b : F.P) :
    q.middle (d.rootSum+(b+b)) (q.bothTrace x) 1 1 = q.middle (b+b) (q.integral x) 1 1 :=
  (q.middle_right_index d.rootSum (q.bothTrace_middle h x) _).trans (q.integral_index x b).symm

theorem middle_integral (hi : IsIntegral G q.integral) (x : A)
    {u v : G.Point K} (hu : u ∈ F.U) (hv : v ∈ F.U) (b : F.P) :
    q.middle (d.rootSum+(b+b)) (q.bothTrace x) u v = q.middle (b+b) (q.integral x) u v := by
  have he := q.middle_integral_identity h (G.regularL u (G.regularR v x)) b
  rwa [q.bothTrace_left h hu,q.bothTrace_right h hv,hi.left,
    hi.right_upper q.separates q.parameters hv,q.middle_left,q.middle_left,
    q.middle_right,q.middle_right,one_mul,one_mul] at he

/-- The intrinsic Haar operator gives the shifted middle coefficient
formula over any smooth group with the stated root spaces. -/
theorem haar (hc : F.T.SelfCentralizing) (s : G.Smooth) : q.Haar := by
  intro x
  have hi := q.isIntegral h hc s
  obtain ⟨y,hy⟩ := squares_root (fun z => IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2))
    (hi.square x)
  refine ⟨y,fun u hu v hv b => ?_⟩
  rw [q.middle_integral h hi x hu hv,← hy,q.middle_square]

end CharTwo.AffineGroup.Flag.Data.SectionData
