import PhaseTwo.ManuscriptEarlyStabilizerUpper
import PhaseTwo.OrbitFieldMarkedPairExpansion

/-! # Rank-one adjoint expansion for the positive cascade -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K] [CharP K 2]

theorem fixed_vector {a : F.P} (q : F.Parameter a) (g : G.Point K)
    (h : ∀ x, Commute (q.u x) g) : localAd g q.vector = q.vector := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [localAd,Hom.tangent_apply,Parameter.vector_apply,Parameter.vector_apply]
  have hp : q.path.eval ((conjugate g⁻¹).pull b) = q.path.eval b := by
    apply Polynomial.funext
    intro x
    rw [← Point.specializeAt_eval,← Point.specializeAt_eval,q.path_at,← Hom.point_eval,
      conjugate_at,inv_inv,← (h x).eq,mul_inv_cancel_right]
  rw [hp]

variable [Algebra.FiniteType K A] (red : G.Reductive) (r : d.CascadeParameters)
include red

theorem upper_field (c : ↥d.cascade → K) (i : ↥d.cascade) :
    localAd (upper r c) (r.E i) = r.E i + c i • (r.root i).corootTangent +
      c i ^ 2 • (r.root i).plus.vector := by
  obtain ⟨p,hs,he⟩ := r.extend red
  let x (j : ↥d.cascade) := (p.member j).plus.u (c j)
  have hnd : d.order.Nodup := d.ordered_nodup d.ordered
  have hperm : d.order.Perm (i :: d.order.erase i) := List.perm_cons_erase (d.order_mem i)
  have hpw : d.order.Pairwise (fun a b => Commute (x a) (x b)) :=
    List.Pairwise.imp (fun {a b} hab => (hs.support.strong p).pp a b hab (c a) (c b)) hnd
  have hx : upper r c = x i * ((d.order.erase i).map x).prod := by
    simp only [upper,rootElement_k,← he]
    exact (hperm.map x).prod_eq' (List.pairwise_map.mpr hpw)
  have hf : localAd ((d.order.erase i).map x).prod (r.E i) = r.E i := by
    unfold CascadeParameters.E
    rw [← he]
    refine fixed_vector (p.member i).minus _ (fun t => OrderedProduct.commute ?_)
    intro j hj
    have hji : j ≠ i := fun h => (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 (h ▸ hj)
    exact ((hs.support.strong p).pm j i hji (c j) t).symm
  rw [hx,localAd_mul,hf]
  let := red.domain
  obtain ⟨hr,hd⟩ := root_structure K G red F d
  have ha := d.recursion.subset i.property
  have h := OrbitFieldMarkedPair.rank_one (r.root i) ha hs.support hd hr (c i) 1
  rw [one_smul,map_smul,(r.root i).coroot_bracket ha,mul_one,smul_smul,← sq] at h
  simp only [x,he]
  exact h

end
end PhaseTwo.Manuscript.Stabilizer
