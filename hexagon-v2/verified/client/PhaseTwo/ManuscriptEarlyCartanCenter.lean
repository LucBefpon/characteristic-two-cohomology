import PhaseTwo.ManuscriptEarlyCartanGrading
import CharTwo.CentralFlags
import CharTwo.VertexTrivialCharacter

/-! # The center acts trivially under the weight hypotheses of Proposition 7.1 -/

namespace PhaseTwo.Manuscript.Cartan
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open CharTwo.Vertex CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Manuscript.Hull
open CharTwo.Extension.FaceCartan (cartanFaceFamily cartanFace)
open AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {L : AddSubgroup F.P} {X : G.AlgebraAction B}
    {a b : F.P} {m n : ℤ} {x y : B}

open CharTwo.Lattice
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {c : G.Point K} (hc : ∀ g : G.Point K, c*g = g*c)

include hc red in
theorem character_trivial (ha : a ∈ d.Λ) : F.T.χ a c = 1 := by
  have ht : c ∈ F.T.τ.range := center_le_torus red F.T F.maximal
    (Subgroup.mem_center_iff.mpr (fun g => (hc g).symm))
  obtain ⟨t,rfl⟩ := ht
  let w := (d.orderSectionData red).representative
  obtain ⟨t',ht',hm⟩ := w.acts t
  rw [mul_assoc,hc w.n,inv_mul_cancel_left] at ht'
  obtain rfl := F.T.injective ht'
  have he := hm a
  have hw : d.w₀ a = -a := by
    have h := (d.mem_Γ a).mp ha.1
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  rw [hw,character_neg] at he
  have hu : character a t * character a t = 1 :=
    (congrArg (· * character a t) he.symm).trans (inv_mul_cancel _)
  have h : (character a t : K)^2 = (1 : K)^2 := by
    rw [pow_two,← Units.val_mul,hu,Units.val_one,one_pow]
  rw [F.T.χ_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  rwa [CharTwo.neg_eq] at h

namespace UpperIso
variable (e : UpperIso d J L X)
include e red hc

theorem central_weight (a : F.P) (hx : x ∈ d.weight X.rep a) :
    X.rep.onPoints c x = x := by
  by_cases h0 : x = 0
  · rw [h0,map_zero]
  have ht : c ∈ F.T.τ.range := center_le_torus red F.T F.maximal
    (Subgroup.mem_center_iff.mpr (fun g => (hc g).symm))
  let r := F.T.χ a c
  let S := LinearMap.ker (X.rep.onPoints c - r • LinearMap.id)
  have mem (z : B) : z ∈ S ↔ X.rep.onPoints c z = r • z := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  have hs : CharTwo.Symbol.Weights.Stable X.rep.onPoints S := by
    intro g z hz
    apply (mem _).mpr
    rw [← mul_apply_eq_comp,← map_mul,hc,map_mul,mul_apply_eq_comp,
      (mem _).mp hz,map_smul]
  have he : X.rep.onPoints c x = r • x := (d.weights.mem_eig _).mp hx c ht
  obtain ⟨b,_,y,hy,hn,hh⟩ := highest_bound red d hs ((mem _).mpr he) h0
  have hb : b ∈ d.Λ := (e.support red hh hn).1.1
  have hy' : X.rep.onPoints c y = F.T.χ b c • y := (d.weights.mem_eig _).mp hh.2 c ht
  have hr : r = 1 := by
    apply smul_left_injective K hn
    change r • y = (1 : K) • y
    rw [← (mem y).mp hy,hy',character_trivial red hc hb]
  rw [he,hr,one_smul]

theorem central (x : B) : X.act c x = x := by
  rw [← X.act_rep,← (d.split X.rep).sum_proj x,map_sum]
  exact Finset.sum_congr rfl fun a _ => e.central_weight red hc a
    ((d.split X.rep).weight_proj _ _)

end UpperIso

end
end PhaseTwo.Manuscript.Cartan
