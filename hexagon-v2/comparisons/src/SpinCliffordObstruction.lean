import SpinCliffordDual

/-!
# A special isometry with no normalized implementer over the dual numbers
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

open CharTwo CharTwo.AffineGroup

theorem similar_scalar {P Q : Mat n R} {g : End n alt R}
    (h : Realizes P g) (hg : SO.Orthogonal g) (q : Acts Q g) :
    ∃ r : R, Q = r • P := by
  have he := (h.inverse hg).acts.mul q
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.2)] at he
  obtain ⟨r,hr,_⟩ := centralizer _ he.commutes
  have hu := congrArg (P * ·) hr
  rw [← mul_assoc,h.right,one_mul,mul_smul_comm,mul_one] at hu
  exact ⟨r,hu⟩

theorem unnormalized [CharP R 2] (x : Space n alt R) {a : R} (h : a * form x = 1) :
    Acts (phi x) (mirror x a) := by
  intro v
  have hb := polar_relation (phi (R := R)) (fun z : Space n alt R => phi_square z) v x
  rw [move,map_add,map_smul,add_mul,smul_mul_assoc,phi_square,smul_smul,
    mul_right_comm a,h,one_mul,← hb,← add_assoc,twice R,zero_add]

def plane (alt : Bool) (i : Fin n) (t : R) := t • E R alt i + F R alt i

theorem plane_norm [CharP R 2] (i : Fin n) (t : R) : form (plane alt i t) = t := by
  rw [plane,q_add,SO.form_smul,q_E,q_F,mul_zero,zero_add,zero_add,B_smul,B_E,F,
    Pi.single_eq_same,mul_one]

theorem plane_map (i : Fin n) (t : R) (u : R →+* S) :
    u ∘ plane alt i t = plane alt i (u t) := by
  funext j
  simp [plane,E,F,Pi.single_apply,apply_ite u]

theorem norm_product [CharP R 2] (x y : Space n alt R) (hy : form y = 1) :
    rev (phi x * phi y) * (phi x * phi y) = form x • (1 : Mat n R) := by
  rw [rev_mul,rev_phi,rev_phi,mul_assoc,← mul_assoc (phi x),phi_square,
    smul_mul_assoc,one_mul,mul_smul_comm,phi_square,hy,one_smul]

theorem scalar_norm {P : Mat n R} {g : End n alt R} (h : Realizes P g) (r : R) :
    rev (r • P) * (r • P) = r^2 • (1 : Mat n R) := by
  rw [map_smul,smul_mul_assoc,mul_smul_comm,h.left,smul_smul,← sq]

variable {K : Type} [Field K] [CharP K 2]

theorem no_implementer (i : Fin n) (alt : Bool) :
    ∃ g : End n alt (DualRing K), SO.Orthogonal g ∧ g.map (residue K) = 1 ∧
      ∀ P : Mat n (DualRing K), ¬Realizes P g := by
  let := dual_char K
  let t := unitJet K
  let x := plane alt i t
  let y := plane alt i (1 : DualRing K)
  have hx : t * form x = 1 := by rw [show form x = t from plane_norm i t,← sq,unitJet_sq]
  have hy : 1 * form y = 1 := by rw [one_mul]; exact plane_norm i _
  let g := mirror x t * mirror y 1
  have hg : SO.Orthogonal g := Isom.product (mirror_orthogonal _ hx) (mirror_orthogonal _ hy)
  refine ⟨g,hg,?_,?_⟩
  · change (residue K).toRingHom.mapMatrix g = 1
    rw [show g = _ * _ from rfl,map_mul]
    rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,mirror_map,mirror_map]
    simp only [x,y,plane_map,t,map_one]
    rw [show (residue K).toRingHom (unitJet K) = 1 from unitJet_origin K,mirror_square]
  intro P hP
  let Q := phi x * phi y
  have hn : rev Q * Q = t • (1 : Mat n (DualRing K)) := by
    exact (norm_product x y (plane_norm _ _)).trans
      (congrArg (· • (1 : Mat n (DualRing K))) (plane_norm (alt := alt) i t))
  obtain ⟨r,hr⟩ := similar_scalar hP hg ((unnormalized x hx).mul (unnormalized y hy))
  change Q = r • P at hr
  rw [hr,scalar_norm hP] at hn
  exact nonsquare K r (scalar_injective _ _ hn)

variable [IsAlgClosed K]

theorem special_obstruction (hn : 0 < n) (hs : (special K n alt).Smooth) (hf : Full K n alt) :
    ∃ y : (special K n alt).Point (DualRing K), ∀ P, ¬Realizes P (toMatrix y) := by
  let := finite K n alt
  obtain ⟨g,hg,ho,hn⟩ := no_implementer (K := K) (⟨0,hn⟩ : Fin n) alt
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) g).mpr hg
  obtain ⟨b,hb⟩ := clopen hs hf
  have he : Point.extend (residue K) y = 1 := by
    apply matrix_injective
    rw [matrix_extend,ho,map_one]
  have hz : y.eval b = 0 := by
    apply dual_idem (by rw [← map_pow,hb.idem])
    change (Point.extend (residue K) y).eval b = 0
    rw [he,Point.one_eval,hb.counit,map_zero]
  exact ⟨Hull.lift _ ((hb.test y).mpr hz),hn⟩

#print axioms special_obstruction

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
