import PhaseTwo.ParityLeviFraction
import PhaseTwo.MinorLaw

/-!
# Recovering the lower factor of the open cell

The same finite-dimensional compression which recovers a central Levi
coefficient also recovers the upper triangular factor of a matrix.
Use the opposite grading to get a rational formula for any regular
function of the lower factor. Its denominator is nonzero at the identity.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

open PhaseTwo.Parity.Levi CharTwo.Vertex

def RightFraction (F : G.Flag) (h : G.Point K → K) : Prop :=
  ∃ z d : A, G.ε d ≠ 0 ∧ ∀ l ∈ F.U, ∀ t : TorusPoints K F.rank, ∀ v ∈ F.Uminus,
    (l * F.T.τ t * v).eval z = (l * F.T.τ t * v).eval d * h v

theorem right_sum {I : Type} (S : Finset I) (p : I → G.Point K → K)
    (h : ∀ i ∈ S, RightFraction F (p i)) :
    RightFraction F (fun v => ∑ i ∈ S, p i v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,d,hd,hz⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨w,e,he,hw⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨z*e+w*d,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_⟩
    intro l hl t v hv
    dsimp only
    rw [Finset.sum_insert hi,map_add,map_mul,map_mul,map_mul,hz l hl t v hv,hw l hl t v hv]
    ring

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {π : Action K (G.Point K) V} {i : F.P} {x : V}

theorem right_weight (red : G.Reductive) (d : F.Data)
    (s : F.T.testWeights.Split π) (reg : RegularCoefficients π)
    (hx : x ∈ F.T.testWeights.eig π i) (q : V →ₗ[K] K) :
    RightFraction F (fun v => q (π v⁻¹ x)) := by
  let η := -d.twiceRho
  obtain ⟨z,c,hc,hz⟩ := regular_inverse (compression s η i)
    (compression_regular s reg η i) q x
  obtain ⟨w,e,he,hw⟩ := regular_fraction F.T η (F.T.charLift i)
  have h₁ := (F.T.central (⊤ : Subgroup (G.Point K))).one_mem
  have h₂ : G.ε c ≠ 0 := by
    change (1 : G.Point K).eval c ≠ 0
    rw [hc]
    exact compression_det s η i h₁
  have h₃ : G.ε e ≠ 0 := he _ h₁
  refine ⟨z*w,c*e,by rw [map_mul]; exact mul_ne_zero h₂ h₃,?_⟩
  intro l hl t v hv
  have hl' : l ∈ F.T.rising (-η) := by
    rw [show -η = d.twiceRho by unfold η; rw [neg_neg],← SetLike.mem_coe,← (d.radicals red).1]
    exact hl
  have ht : F.T.τ t ∈ F.T.central ⊤ := F.T.le_central le_top ⟨t,rfl⟩
  have hv' : v ∈ F.T.rising η := by
    rw [← SetLike.mem_coe,← (d.radicals red).2]
    exact hv
  have h := (compression_solve s reg hl' ht hv' hx).1
  rw [map_mul,map_mul,hz _ _ h,hw l hl' _ ht v hv']
  dsimp only
  rw [F.T.charLift_eval,← map_inv,
    F.T.test_eig_iff.mp hx,map_smul,map_smul,smul_eq_mul,character_inv]
  have hcancel : (↑((character i t)⁻¹) : K) * (character i t : K) = 1 :=
    (character i t).inv_val
  linear_combination (l * F.T.τ t * v).eval c * (l * F.T.τ t * v).eval e *
    q (π v⁻¹ x) * hcancel

theorem right_regular (red : G.Reductive) (d : F.Data) (b : A) :
    RightFraction F (fun v => v.eval b) := by
  let W := orbitSpan G b
  let : Module.Finite K W := orbit_finite G b
  let π := (orbitSpan_stable G b).restrict
  have reg : RegularCoefficients π := (regular_coefficients G).restrict (orbitSpan_stable G b)
  let s := F.T.split_regular reg
  let q := G.ε.toLinearMap.comp W.subtype
  let x : W := ⟨b,orbit_mem G b⟩
  have he : (fun v : G.Point K => v.eval b) =
      fun v => ∑ i ∈ s.support x, q (π v⁻¹ (s.proj i x)) := by
    funext v
    rw [← map_sum,← map_sum,s.sum_proj]
    change v.eval b = G.ε (G.regularL v⁻¹ b)
    rw [← G.regular_one,G.regular_left,inv_inv,mul_one,G.regular_apply]
  rw [he]
  exact right_sum _ _ fun i _ => right_weight red d s reg (s.weight_proj i x) q

end
end PhaseTwo.Minor
